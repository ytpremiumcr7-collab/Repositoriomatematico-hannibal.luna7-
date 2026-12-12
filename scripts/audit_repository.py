"""Strict Lean, all tracked example surfaces, and CLI reproducibility for MathAudit."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
import csv
import math
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS={'propext','Classical.choice','Quot.sound'}
DETERMINISTIC=['cero_entropy_mechanism','apu_hamming','procurement_entropy_audit','b2_branch_selection','ising_path_report','b2_two_cycle_certificate','ising_plaquette','pca_attention_probe','strict_attention_k4','section15_cutoffs']
REPORTS={
    'directed_bridges': 'bridge_',
    'ising_groups_report': 'ising_group_',
    'ising_mh_report': 'ising_mh_',
    'ising_mono_report': 'ising_mono_',
    'lego_exhaustive': 'lego_',
    'reversible_field_report': 'field_tilt_',
}
CLOCK_DERIVED={'energy_speedup','magnetization_speedup','energy_per_second'}


def cmd(args):
    r=subprocess.run(args,cwd=ROOT,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if r.returncode: raise RuntimeError(f'{args} failed:\n{r.stdout}')
    return r.stdout


def clean_lean(path):
    msg=cmd(['lake','env','lean','-DwarningAsError=true',str(path)])
    if re.search(r'\bsorryAx\b|warning:',msg):
        raise RuntimeError(f'Lean warnings or unproved declarations in {path}:\n{msg}')
    return msg


def lean_audit(tmp,jobs):
    mods=sorted((ROOT/'MathAudit').glob('*.lean'))
    exported=set(re.findall(r'^public import MathAudit\.(\w+)$',(ROOT/'MathAudit.lean').read_text(),re.M))
    assert exported=={p.stem for p in mods},'root module and files disagree'
    suites=sorted((ROOT/'tests').glob('*.lean'))
    print(cmd(['lake','build']).strip(),flush=True)
    theorem_names=[]
    for p in mods:
        text=p.read_text()
        if re.search(r'^\s*(?:public\s+)?axiom\s',text,re.M):
            raise AssertionError(f'explicit axiom in {p.name}')
        # The library uses namespace AuditoriaUsuario for these public declarations.
        theorem_names.extend(re.findall(r'^(?:theorem|lemma) ([^\s({:\[]+)',text,re.M))
    if len(theorem_names)!=len(set(theorem_names)):
        raise AssertionError('duplicate theorem names in axiom inventory')
    axioms_file=tmp/'AllAxioms.lean'
    axioms_file.write_text('import MathAudit\n'+''.join(
        f'#print axioms AuditoriaUsuario.{name}\n' for name in theorem_names))
    with ThreadPoolExecutor(jobs) as e:
        for p,msg in zip(mods+suites+[axioms_file],e.map(clean_lean,mods+suites+[axioms_file])):
            if p==axioms_file:
                records=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",msg)
                assert len(records)==len(theorem_names),(len(records),len(theorem_names),msg)
                for name,items in records:
                    assert set(items.replace('\n','').replace(' ','').split(','))-{''}<=ALLOWED_AXIOMS,name
            else:
                print(f'OK Lean {p.relative_to(ROOT)}',flush=True)
    print(f'Axioms checked: {len(theorem_names)} public theorems; {len(suites)} suites; {len(mods)} modules',flush=True)


def compare_csv(result,expected):
    with result.open() as a, expected.open() as b:
        x,y=csv.DictReader(a),csv.DictReader(b)
        assert x.fieldnames==y.fieldnames,result.name
        xs,ys=list(x),list(y)
    assert len(xs)==len(ys),result.name
    for i,(left,right) in enumerate(zip(xs,ys),1):
        for k,u in left.items():
            if k in CLOCK_DERIVED or any(s in k for s in ('wall','seconds','clock','per_second')):
                continue
            v=right[k]
            if u==v:
                continue
            try:close=math.isclose(float(u),float(v),rel_tol=5e-10,abs_tol=1e-12)
            except (ValueError,TypeError):close=False
            assert close,(result.name,i,k,u,v)


def examples_audit(tmp,full,jobs,selected=None):
    examples=ROOT/'examples'
    assert set(DETERMINISTIC)|REPORTS.keys()=={p.stem for p in examples.glob('*.py')}
    for p in sorted(examples.glob('*.cpp')):
        cmd(['g++','-std=c++17','-Wall','-Wextra','-Wpedantic','-Werror','-fsyntax-only',str(p)])
        print('OK C++',p.name,flush=True)
    for name in DETERMINISTIC:
        print(cmd([sys.executable,'-B',str(examples/(name+'.py'))]).strip(),flush=True)
    def report(pair):
        name,prefix=pair;dest=tmp/name;args=['--out',str(dest)]
        if not full and name!='directed_bridges':args+=['--exact-only']
        cmd([sys.executable,'-B',str(examples/(name+'.py'))]+args)
        made=sorted(dest.glob('*.csv'))
        assert made,name
        if full:
            assert {p.name for p in made}=={p.name for p in (ROOT/'results').glob(prefix+'*.csv')},name
        for p in made:
            compare_csv(p,ROOT/'results'/p.name)
        return name,len(made)
    runs=REPORTS.items() if selected is None else ((k,REPORTS[k]) for k in selected)
    with ThreadPoolExecutor(jobs) as e:
        total=0
        for name,n in e.map(report,runs):
            total+=n
            print(f'OK {name}: {n} CSV reproductions',flush=True)
    if full and selected is None:
        assert total==len(list((ROOT/'results').glob('*.csv')))
    print(f'Numeric CSV reproduced: {total}; clocks and clock-derived metrics excluded',flush=True)


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('--jobs',type=int,default=3)
    p.add_argument('--full',action='store_true',help='also rerun every empirical benchmark')
    p.add_argument('--only',choices=['lean','examples','all'],default='all')
    p.add_argument('--reports',nargs='+',choices=sorted(REPORTS),help='rerun only selected numeric reports')
    a=p.parse_args()
    with TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        if a.only!='examples':lean_audit(tmp,a.jobs)
        if a.only!='lean':examples_audit(tmp,a.full,a.jobs,a.reports)

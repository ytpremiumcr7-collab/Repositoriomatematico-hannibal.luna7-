// Matched-clock Ising screen. L T field arm seed burn_sweeps seconds trace [check]
#include <algorithm>
#include <chrono>
#include <cmath>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

int main(int argc, char** argv) {
  if (argc != 9 && argc != 10) return 2;
  const int L=std::stoi(argv[1]), N=L*L;
  const double T=std::stod(argv[2]), h=std::stod(argv[3]);
  const std::string arm=argv[4];
  const int seed=std::stoi(argv[5]), burn=std::stoi(argv[6]);
  const double budget=std::stod(argv[7]);
  const bool check=argc==10;
  const bool wolff=arm=="wolff", path=arm=="path1" || arm=="path4" || arm=="path8";
  if (L<3 || !(T>0) || !std::isfinite(T) || !std::isfinite(h) ||
      !(budget>0) || !std::isfinite(budget) || burn<0 ||
      !(path || wolff || arm=="local")) return 2;
  const int cap=path?arm.back()-'0':1;
  std::mt19937_64 rng(seed);
  std::uniform_real_distribution<double> U;
  std::uniform_int_distribution<int> site(0,N-1), size(1,cap);
  std::vector<int> s(N), plus(N), front_seen(N), prefix_seen(N);
  std::vector<int> group, frontier, eligible;
  std::vector<std::vector<int>> nbr(N);
  long long tries=0, complete=0, accept=0, touched=0, work=0;
  int M=0, Eb=0, stamp=0, fst=0;
  for(int i=0;i<N;++i) {
    const int r=i/L,c=i%L;
    nbr[i]={r*L+(c+1)%L,r*L+(c+L-1)%L,((r+1)%L)*L+c,((r+L-1)%L)*L+c};
    s[i]=seed%3==0?1:(seed%3==1?-1:(U(rng)<.5?1:-1)); M+=s[i];
  }
  auto energy=[&](){int e=0;for(int i=0;i<N;++i)e-=s[i]*(s[nbr[i][0]]+s[nbr[i][2]]);return e;};
  Eb=energy();
  const double bond=-std::expm1(-2./T);
  auto make_front=[&](int count) {
    frontier.clear(); ++fst;
    for(int p=0;p<count;++p) for(int j:nbr[group[p]]) {
      if(prefix_seen[j]==stamp || front_seen[j]==fst) continue;
      front_seen[j]=fst; frontier.push_back(j);
    }
  };
  auto attempt=[&](bool measure) {
    ++stamp; group.clear();
    const int root=site(rng), sign=s[root], k=cap>1?size(rng):1;
    group.push_back(root); plus[root]=stamp; prefix_seen[root]=stamp;
    double logq=0.;
    if (wolff) {
      for(std::size_t p=0;p<group.size();++p) for(int j:nbr[group[p]]) {
        if(plus[j]!=stamp && s[j]==sign && U(rng)<bond) {plus[j]=stamp; group.push_back(j);}
      }
    } else if (path && k>1) {
      // Incremental, deduplicated forward frontier. Save growth order.
      frontier.clear(); ++fst; int frontier_work=0;
      auto add=[&](int i){for(int j:nbr[i])if(plus[j]!=stamp && front_seen[j]!=fst) {
        front_seen[j]=fst; frontier.push_back(j);
      }};
      add(root);
      while(static_cast<int>(group.size())<k) {
        eligible.clear();
        for(int j:frontier) if(plus[j]!=stamp) {
          ++frontier_work;if(s[j]==sign)eligible.push_back(j);
        }
        if(eligible.empty())break;
        const int j=eligible[std::uniform_int_distribution<int>(0,static_cast<int>(eligible.size())-1)(rng)];
        plus[j]=stamp;group.push_back(j);add(j);
      }
      if(measure)work+=frontier_work;
      if(static_cast<int>(group.size())!=k) {if(measure){++tries;touched+=group.size();}return static_cast<int>(group.size());}
      // Reverse replay with identical prefixes. A future group member qualifies
      // in both directions; other frontier sites swap their eligibility.
      for(int p=1;p<k;++p) {
        make_front(p); int a=0,b=0, b_direct=0;
        for(int j:frontier){a+=(s[j]==sign); b+=(s[j]!=sign || plus[j]==stamp);
          if(check)b_direct+=((plus[j]==stamp?-s[j]:s[j])==-sign);}
        if(a==0 || b==0 || front_seen[group[p]]!=fst || s[group[p]]!=sign || (check && b_direct!=b))
          throw std::logic_error("invalid replay");
        logq+=std::log(static_cast<double>(a)/b);
        prefix_seen[group[p]]=stamp;
        if(measure)work+=frontier.size();
      }
    }
    int de=0,dm=0;
    for(int i:group){dm-=2*s[i];for(int j:nbr[i])if(plus[j]!=stamp)de+=2*s[i]*s[j];}
    const double logratio=wolff? h*dm/T : (-de+h*dm)/T+logq;
    if(measure){++tries;++complete;touched+=group.size();}
    if(logratio>=0 || U(rng)<std::exp(logratio)){
      for(int i:group)s[i]=-s[i];
      Eb+=de;M+=dm;if(measure)++accept;
      if(check && energy()!=Eb)throw std::logic_error("energy drift");
    }
    return static_cast<int>(group.size());
  };
  // Fixed number of attempts per observation: do not sample at state-dependent
  // cluster-work stopping times, which need not preserve the Gibbs marginal.
  const int per=wolff?1:std::max(1,2*N/(cap+1));
  auto sweep=[&](bool measure){for(int i=0;i<per;++i)attempt(measure);};
  for(int i=0;i<burn;++i)sweep(false);
  using Clock=std::chrono::steady_clock;
  struct Row{double sec; int e,m;};
  std::vector<Row> rows;
  const auto start=Clock::now();
  do {
    sweep(true);
    const double sec=std::chrono::duration<double>(Clock::now()-start).count();
    rows.push_back({sec,Eb,M});
  } while(rows.back().sec<budget);
  int M2=0;for(int si:s)M2+=si;
  if(M!=M2 || Eb!=energy())return 3;
  std::ofstream out(argv[8]);out<<std::setprecision(12);
  out<<"seconds,bond_energy,magnetization\n";
  for(const auto& r:rows)out<<r.sec<<','<<r.e<<','<<r.m<<'\n';
  if(!out)return 4;
  std::cout<<tries<<','<<complete<<','<<accept<<','<<touched<<','<<work<<'\n';
}

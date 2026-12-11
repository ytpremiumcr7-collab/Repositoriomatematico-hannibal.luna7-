#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <random>
#include <string>
#include <vector>

int main(int argc, char** argv) {
  // L T method seed burn_sweeps recorded_sweeps trace.bin
  if (argc != 8) return 2;
  int L=std::stoi(argv[1]), N=L*L, mode=std::stoi(argv[3]), seed=std::stoi(argv[4]);
  int burn=std::stoi(argv[5]), keep=std::stoi(argv[6]);
  double T=std::stod(argv[2]), beta=1/T;
  if (L < 3 || T <= 0 || mode < 0 || mode > 2 || burn < 0 || keep < 1) return 2;
  std::vector<int> s(N);
  std::vector<std::array<int,4>> adj(N);
  int E=0,M=0;
  std::mt19937_64 rng(seed);
  std::uniform_int_distribution<int> site(0,N-1);
  std::uniform_real_distribution<double> U(0.,1.);
  for(int i=0;i<N;++i) {
    int r=i/L,c=i%L;
    adj[i]={r*L+(c+1)%L, r*L+(c+L-1)%L, ((r+1)%L)*L+c, ((r+L-1)%L)*L+c};
    // Two +, two -, one random start in the five default runs.
    s[i]=seed%5<2 ? 1 : (seed%5<4 ? -1 : (U(rng)<.5 ? 1 : -1));
    M+=s[i];
  }
  for(int i=0;i<N;++i) E-=s[i]*(s[adj[i][0]]+s[adj[i][2]]);
  // Freeze the positive homogeneous solution of m=tanh(4 beta m).
  double m=0;
  if(mode==1 && 4*beta>1) {
    double lo=0,hi=1;
    for(int k=0;k<80;++k) {
      double x=(lo+hi)/2;
      if(std::tanh(4*beta*x)>x) lo=x; else hi=x;
    }
    m=std::min((lo+hi)/2,1-1e-12);
  }
  // mode 0: uniform redraw plus Hastings; mode 1: field biased;
  // mode 2: local Gibbs heat bath (each proposal is accepted).
  double qplus=(1+m)/2;
  double pflip[2][5], accept[2][5];
  for(int a=0;a<2;++a) for(int b=0;b<5;++b){
    int dE=2*(a ? 1 : -1)*(-4+2*b);
    double a0=a ? 1-qplus : qplus;
    pflip[a][b]=mode==2 ? 1/(1+std::exp(beta*dE)) : a0;
    accept[a][b]=mode==2 ? 1. :
      std::exp(std::min(0.,-beta*dE+std::log1p(-a0)-std::log(a0)));
  }
  long long proposed=0, moved=0;
  std::vector<std::int32_t> trace;
  trace.reserve(keep*2);
  auto start=std::chrono::steady_clock::now(), start_keep=start;
  for(int t=0;t<burn+keep;++t) {
    if(t==burn) start_keep=std::chrono::steady_clock::now();
    for(int k=0;k<N;++k) {
      const int i=site(rng);
      const int h=s[adj[i][0]]+s[adj[i][1]]+s[adj[i][2]]+s[adj[i][3]];
      const int a=(s[i]+1)/2,b=(h+4)/2;
      if(U(rng)<pflip[a][b]) {
        if(t>=burn) ++proposed;
        if(mode==2 || U(rng)<accept[a][b]) {
          E+=2*s[i]*h;
          M-=2*s[i]; s[i]=-s[i];
          if(t>=burn) ++moved;
        }
      }
    }
    if(t>=burn){trace.push_back(E);trace.push_back(M);}
  }
  auto end=std::chrono::steady_clock::now();
  int Ec=0,Mc=0;
  for(int i=0;i<N;++i) {
    Ec-=s[i]*(s[adj[i][0]]+s[adj[i][2]]);
    Mc+=s[i];
  }
  if(Ec!=E || Mc!=M) return 3;
  std::ofstream out(argv[7],std::ios::binary);
  out.write(reinterpret_cast<const char*>(trace.data()),sizeof(std::int32_t)*trace.size());
  if(!out) return 4;
  std::cout<<std::setprecision(16)<<m<<","<<proposed<<","<<moved<<","
    <<std::chrono::duration<double>(end-start_keep).count()<<","
    <<std::chrono::duration<double>(end-start).count()<<"\n";
}

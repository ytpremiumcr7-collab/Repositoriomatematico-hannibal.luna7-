// State-independent geometric group proposals. Uniform for k <= 4, frontier
// growth (not uniform over sets) for k > 4. Spins enter only the acceptance test.
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <vector>

int main(int argc, char** argv) {
  if(argc!=8 && argc!=9) return 2; // L T Kmax seed burn keep trace [h]
  int L=std::stoi(argv[1]),N=L*L,K=std::stoi(argv[3]),seed=std::stoi(argv[4]);
  int burn=std::stoi(argv[5]),keep=std::stoi(argv[6]);
  double T=std::stod(argv[2]);
  double h=argc==9 ? std::stod(argv[8]) : 0.;
  bool wolff=K==-1, exact64=K==-2;
  if(exact64 && L!=10) return 2;
  if(L<3 || (!wolff && !exact64 && (K<1 || K>N)) || T<=0 || burn<0 || keep<1) return 2;
  if(wolff || exact64) K=1;
  const double bond=-std::expm1(-2/T);
  std::mt19937_64 rng(seed);
  std::uniform_real_distribution<double> U(0.,1.);
  std::uniform_int_distribution<int> sites(0,N-1), sizes(1,K);
  std::vector<int> spin(N),inside(N),frontSeen(N);
  std::vector<std::array<int,4>> adj(N);
  std::vector<int> group,front;
  group.reserve(K); front.reserve(N);
  int E=0,M=0;
  for(int i=0;i<N;++i) {
    int r=i/L,c=i%L;
    adj[i]={r*L+(c+1)%L,r*L+(c+L-1)%L,((r+1)%L)*L+c,((r+L-1)%L)*L+c};
    spin[i]=seed%5<2?1:(seed%5<4?-1:(U(rng)<.5?1:-1));
    M+=spin[i];
  }
  auto energy=[&](){
    int x=0;
    for(int i=0;i<N;++i) x-=spin[i]*(spin[adj[i][0]]+spin[adj[i][2]]);
    return x;
  };
  E=energy();
  std::vector<std::vector<std::vector<int>>> anchored(5);
  anchored[1]={{0}};
  for(int k=2;k<=std::min(K,4);++k) {
    std::set<std::vector<int>> unique;
    for(const auto& g:anchored[k-1]) for(int i:g) for(int j:adj[i]){
      if(std::binary_search(g.begin(),g.end(),j)) continue;
      auto next=g;
      next.insert(std::lower_bound(next.begin(),next.end(),j),j);
      unique.insert(next);
    }
    anchored[k].assign(unique.begin(),unique.end());
  }
  const int per=wolff?1:(exact64?static_cast<int>(std::lround(N/4.15)):
    std::max(1,static_cast<int>(std::lround(2.0*N/(K+1)))));
  std::vector<int> order(N),member(N),seen(N),queue;
  std::iota(order.begin(),order.end(),0);
  int attempt_stamp=0;
  std::array<double,161> accept{}; // slots 0..160 inconsequential above cached range
  for(int i=0;i<=160;++i) accept[i]=std::exp(-i/T);
  long long moves=0,touched=0,accepted_spins=0;
  int stamp=0;
  std::vector<int32_t> trace; trace.reserve(keep*2);
  auto start=std::chrono::steady_clock::now();
  auto measured=start;
  for(int t=0;t<burn+keep;++t){
    if(t==burn) measured=std::chrono::steady_clock::now();
    for(int p=0;p<per;++p){
      ++stamp;
      int k=sizes(rng),root=sites(rng);
      group.clear();
      if(wolff){
        group.push_back(root); inside[root]=stamp;
        for(std::size_t at=0;at<group.size();++at) for(int j:adj[group[at]]){
          if(inside[j]!=stamp && spin[j]==spin[root] && U(rng)<bond){
            inside[j]=stamp; group.push_back(j);
          }
        }
        k=static_cast<int>(group.size());
      } else if(exact64 && U(rng)<.05){
        k=64;
        bool found=false;
        for(int attempt=0;attempt<1024 && !found;++attempt){
          ++attempt_stamp;
          for(int a=0;a<k;++a){
            int b=std::uniform_int_distribution<int>(a,N-1)(rng);
            std::swap(order[a],order[b]);member[order[a]]=attempt_stamp;
          }
          queue.clear();queue.push_back(order[0]);seen[order[0]]=attempt_stamp;
          for(std::size_t at=0;at<queue.size();++at) for(int j:adj[queue[at]])
            if(member[j]==attempt_stamp && seen[j]!=attempt_stamp){
              seen[j]=attempt_stamp;queue.push_back(j);
            }
          found=static_cast<int>(queue.size())==k;
        }
        if(!found){ // explicit self-loop; never change the proposal by reading spins
          if(t>=burn) touched+=k; // intended budget; wall includes all attempts
          continue;
        }
        for(int j:queue){group.push_back(j);inside[j]=stamp;}
      } else if(k<=4){
        const auto& g=anchored[k][std::uniform_int_distribution<std::size_t>(0,anchored[k].size()-1)(rng)];
        for(int i:g){
          int j=((i/L+root/L)%L)*L+(i%L+root%L)%L;
          group.push_back(j); inside[j]=stamp;
        }
      } else {
        front.clear();
        auto add=[&](int i){
          group.push_back(i); inside[i]=stamp;
          for(int j:adj[i]) if(inside[j]!=stamp && frontSeen[j]!=stamp){
            front.push_back(j); frontSeen[j]=stamp;
          }
        };
        add(root);
        while(static_cast<int>(group.size())<k){
          auto j=std::uniform_int_distribution<std::size_t>(0,front.size()-1)(rng);
          int i=front[j]; front[j]=front.back(); front.pop_back();
          add(i);
        }
      }
      int delta=0,dm=0;
      for(int i:group){
        dm-=2*spin[i];
        for(int j:adj[i]) if(inside[j]!=stamp) delta+=2*spin[i]*spin[j];
      }
      if(t>=burn) touched+=k;
      // ΔU=-h ΔM. A Wolff proposal already balances the zero-field interaction.
      const double de=(wolff?0:delta)-h*dm;
      if(de<=0 || U(rng)<((h==0 && !wolff && delta<=160)?accept[delta]:std::exp(-de/T))){
        if(t>=burn) { ++moves; accepted_spins+=k; }
        E+=delta; M+=dm;
        for(int i:group) spin[i]=-spin[i];
      }
    }
    if(t>=burn){trace.push_back(E);trace.push_back(M);}
  }
  auto end=std::chrono::steady_clock::now();
  int Mc=0; for(int x:spin) Mc+=x;
  if(E!=energy() || M!=Mc) return 3;
  std::ofstream out(argv[7],std::ios::binary);
  out.write(reinterpret_cast<const char*>(trace.data()),sizeof(std::int32_t)*trace.size());
  if(!out) return 4;
  std::cout<<std::setprecision(16)<<per<<","<<moves<<","<<touched<<","<<accepted_spins<<","
    <<std::chrono::duration<double>(end-measured).count()<<"\n";
}

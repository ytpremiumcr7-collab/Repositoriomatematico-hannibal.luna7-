// Exact uniform selection from each eligible sign/size pool, k <= 4.
// L T cap seed burn keep trace; cap 0 is single-spin Metropolis.
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <random>
#include <set>
#include <string>
#include <vector>

struct Group {
  std::vector<int> nodes;
  int sum=0, pos=0;
};

int main(int argc,char** argv){
  if(argc!=8) return 2;
  int L=std::stoi(argv[1]),N=L*L,cap=std::stoi(argv[3]),seed=std::stoi(argv[4]);
  int burn=std::stoi(argv[5]),keep=std::stoi(argv[6]);
  double T=std::stod(argv[2]);
  if(L<3 || T<=0 || cap<0 || cap>4 || burn<0 || keep<1)return 2;
  std::mt19937_64 rng(seed);
  std::uniform_real_distribution<double> U(0.,1.);
  std::uniform_int_distribution<int> site(0,N-1),sizes(1,std::max(1,cap)),sign(0,1);
  std::vector<int> s(N), member(N), A;
  std::vector<std::array<int,4>> adj(N);
  std::vector<std::vector<int>> incident(N);
  std::vector<Group> groups;
  std::array<std::array<std::vector<int>,2>,5> pool;
  int E=0,M=0, stamp=0;
  for(int i=0;i<N;++i){
    int r=i/L,c=i%L;
    adj[i]={r*L+(c+1)%L,r*L+(c+L-1)%L,((r+1)%L)*L+c,((r+L-1)%L)*L+c};
    s[i]=seed%5<2?1:(seed%5<4?-1:(U(rng)<.5?1:-1));M+=s[i];
  }
  auto energy=[&](){int out=0; for(int i=0;i<N;++i)out-=s[i]*(s[adj[i][0]]+s[adj[i][2]]);return out;};
  E=energy();
  auto signclass=[](int total,int k){return total==k?1:(total==-k?0:-1);};
  if(cap){
    std::set<std::vector<int>> sets;
    for(int i=0;i<N;++i)sets.insert({i});
    for(int k=1;k<=cap;++k){
      std::set<std::vector<int>> next;
      for(const auto& g:sets){
        int id=static_cast<int>(groups.size()),sum=0;
        for(int i:g){sum+=s[i];incident[i].push_back(id);}
        Group row{g,sum,0};
        int cls=signclass(sum,k);
        if(cls>=0){row.pos=static_cast<int>(pool[k][cls].size());pool[k][cls].push_back(id);}
        groups.push_back(std::move(row));
        if(k<cap)for(int i:g)for(int j:adj[i]){
          if(std::binary_search(g.begin(),g.end(),j))continue;
          auto more=g;
          more.insert(std::lower_bound(more.begin(),more.end(),j),j);
          next.insert(std::move(more));
        }
      }
      sets.swap(next);
    }
  }
  const int per=cap ? std::max(1,static_cast<int>(std::lround(2.0*N/(cap+1)))) : N;
  std::vector<int> changes(groups.size()), visited(groups.size()), chosen;
  std::vector<int32_t> trace;
  trace.reserve(keep*2);
  long long attempted=0,empty=0,proposed_spins=0,accepted=0;
  auto start=std::chrono::steady_clock::now();
  for(int t=0;t<burn+keep;++t){
    if(t==burn)start=std::chrono::steady_clock::now();
    for(int j=0;j<per;++j){
      ++stamp;
      if(t>=burn)++attempted;
      int k=cap?sizes(rng):1, old_count=1, rev_count=1, sigma=0;
      chosen.clear();A.clear();
      if(cap){
        sigma=sign(rng);
        const auto& candidates=pool[k][sigma];
        old_count=static_cast<int>(candidates.size());
        if(!old_count){if(t>=burn)++empty;continue;}
        const auto& items=groups[candidates[std::uniform_int_distribution<int>(0,old_count-1)(rng)]].nodes;
        chosen.assign(items.begin(),items.end());
        rev_count=static_cast<int>(pool[k][1-sigma].size());
        for(int i:chosen)for(int id:incident[i]){
          if(visited[id]!=stamp){visited[id]=stamp;changes[id]=0;A.push_back(id);}
          changes[id]-=2*s[i];
        }
        for(int id:A){
          auto& g=groups[id];int k2=static_cast<int>(g.nodes.size());
          if(k2==k){
            rev_count-=signclass(g.sum,k2)==1-sigma;
            rev_count+=signclass(g.sum+changes[id],k2)==1-sigma;
          }
        }
        if(rev_count<=0)return 5;
      }else chosen.push_back(site(rng));
      int dm=0,de=0;
      for(int i:chosen)member[i]=stamp;
      for(int i:chosen){
        dm-=2*s[i];
        for(int j:adj[i])if(member[j]!=stamp)de+=2*s[i]*s[j];
      }
      double log_ratio=-de/T+(cap ? std::log(old_count/static_cast<double>(rev_count)) : 0.);
      if(t>=burn)proposed_spins+=k;
      if(log_ratio<0 && U(rng)>=std::exp(log_ratio))continue;
      if(t>=burn)++accepted;
      E+=de;M+=dm;
      for(int i:chosen)s[i]=-s[i];
      for(int id:A){
        auto& g=groups[id];int k2=static_cast<int>(g.nodes.size());
        int a=signclass(g.sum,k2),b=signclass(g.sum+changes[id],k2);
        g.sum+=changes[id];
        if(a==b)continue;
        if(a>=0){
          auto& p=pool[k2][a];
          int last=p.back(); p[g.pos]=last;groups[last].pos=g.pos;p.pop_back();
        }
        if(b>=0){
          auto& p=pool[k2][b];g.pos=static_cast<int>(p.size());p.push_back(id);
        }
      }
    }
    if(t>=burn){trace.push_back(E);trace.push_back(M);}
  }
  auto end=std::chrono::steady_clock::now();
  int M2=0; for(int x:s)M2+=x;
  if(E!=energy() || M!=M2)return 3;
  std::array<std::array<int,2>,5> fresh{};
  for(std::size_t id=0;id<groups.size();++id){
    const auto& g=groups[id];int total=0;
    for(int j:g.nodes)total+=s[j];
    if(total!=g.sum)return 6;
    int k=static_cast<int>(g.nodes.size()),cls=signclass(total,k);
    if(cls>=0){++fresh[k][cls];if(pool[k][cls][g.pos]!=static_cast<int>(id))return 6;}
  }
  for(int k=1;k<=cap;++k)for(int cls=0;cls<2;++cls)
    if(fresh[k][cls]!=static_cast<int>(pool[k][cls].size()))return 6;
  std::ofstream out(argv[7],std::ios::binary);
  out.write(reinterpret_cast<const char*>(trace.data()),sizeof(int32_t)*trace.size());
  if(!out)return 4;
  std::cout<<std::setprecision(16)<<attempted<<","<<empty<<","<<proposed_spins<<","<<accepted<<","
    <<std::chrono::duration<double>(end-start).count()<<"\n";
}

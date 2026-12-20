#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
struct Record{int a,b,next;};
U mix(U x){
 x+=0x9e3779b97f4a7c15ULL;
 x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
 x=(x^(x>>27))*0x94d049bb133111ebULL;
 return x^(x>>31);
}
int main(int argc,char**argv){
 if(argc!=3)return 1;
 int N=stoi(argv[1]),k=stoi(argv[2]);
 if(N<10||N>18000000||k<2)return 2;
 vector<int> factor(N+1),top(N+1),prevprime(N+1);
 vector<U> pref(N+1),atom(N+1);
 for(int p=2;p<=N;p++)if(!factor[p]){
  for(int n=p;n<=N;n+=p){
   factor[n]=p;
   int t=n/p;
   while(t%p==0 && t/p%p==0)t=t/p/p;
   if(t%p){top[n]=p;atom[n]^=mix(p);}
  }
 }
 for(int i=1;i<=N;i++){
  prevprime[i]=factor[i]==i?i:prevprime[i-1];
  pref[i]=pref[i-1]^atom[i];
  if(i>=2 && prevprime[i]<=i/2)throw runtime_error("prime gap");
 }
 int mask=1;while(mask<=N)mask*=2;mask--;
 vector<int> last(mask+1,-1),chain(N+1);
 for(int i=0;i<=N;i++){
  chain[i]=last[pref[i]&mask];last[pref[i]&mask]=i;
 }
 int bm=8*(mask+1)-1;
 vector<int> first(bm+1,-1);
 U cnt=0,probes=0,possible=0,hits=0;
 for(int d=k;d<=N;d++)cnt+=max(0,d-prevprime[d]-k+1);
 vector<Record> data;data.reserve(cnt);
 auto check=[&](int a,int b,int c,int d){
  if(b>=c||a<=0||b-a+1<k||d-c+1<k)throw runtime_error("order");
  ++possible;
  unordered_set<int> odd;
  for(auto [x,y]:{pair{a,b},pair{c,d}})
   for(int i=x;i<=y;i++)for(int n=i;n>1;n/=factor[n])
    if(!odd.insert(factor[n]).second)odd.erase(factor[n]);
  if(odd.empty()){++hits;cout<<a<<" "<<b<<" "<<c<<" "<<d<<endl;}
 };
 for(int d=k;d<=N;d++){
  int maxp=0;
  for(int c=d;c>prevprime[d];--c){
   maxp=max(maxp,top[c]);
   if(d-c+1<k)continue;
   U h=pref[d]^pref[c-1];int ix=h&bm;
   for(int i=first[ix];i!=-1;i=data[i].next){
    auto [a,b,nx]=data[i];
    if(b<c&&(pref[b]^pref[a-1])==h)check(a,b,c,d);
   }
   data.push_back({c,d,first[ix]});first[ix]=int(data.size())-1;
   int p=maxp;
   if(p<=d-c){
    set<int> odd;
    for(int i=c;i<=d;i++)for(int n=i;n>1;n/=factor[n])
      if(!odd.insert(factor[n]).second)odd.erase(factor[n]);
    p=odd.empty()?0:*odd.rbegin();
   }
   if(!p)continue;
   for(int b=p;b<c&&prevprime[b]==p;b++){
    ++probes;
    U f=pref[b]^h;
    for(int i=last[f&mask];i!=-1;i=chain[i]){
     if(i<p&&i+k<=b&&pref[i]==f)check(i+1,b,c,d);
    }
   }
  }
 }
 if(data.size()!=cnt)throw runtime_error("count");
 cerr<<"N="<<N<<" k="<<k<<" prime_free="<<cnt<<" probes="<<probes<<" matches="<<possible<<" squares="<<hits<<endl;
}

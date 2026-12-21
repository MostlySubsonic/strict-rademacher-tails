#include <bits/stdc++.h>
using namespace std;
using I=long long;using H=__int128_t;
constexpr int N=46,L=31,A=1000000,B=95;
constexpr I F=1000000000,inf=100000000000000000LL;
void need(bool x){if(!x)throw runtime_error("rejected");}
struct Bin{int a,b,n;};
using Box=vector<Bin>;
using Poly=array<I,N+1>;
I K,T,C,G[10001],E[32001][2],R[1001][2],W[12000][2],price[N][L],rate[N];
struct Cell{I s,l,r,a,b;};
struct Tail{I l,h,past,pos;};
Cell grid[N][1000];
Tail tail[N][181];
void load(int k,const char *path){
 need(k==2||k==3||k==4);K=k;T=k==2?1414213562:k==3?1732050807:2000000000; // threshold in units 1e-9
 C=k==2?F/4:k==3?F/8:18*F/256;
 ifstream in(path);
 for(int j=0;j<N;j++){
  for(auto &x:price[j])in>>x;
  in>>rate[j];
  for(auto &t:tail[j])in>>t.l>>t.h>>t.past>>t.pos;
  for(int i=B;i<1000;i++){auto &z=grid[j][i];in>>z.s>>z.l>>z.r>>z.a>>z.b;}
 }
 for(auto &x:G)in>>x;
 for(auto &x:E)in>>x[0]>>x[1];
 for(auto &x:R)in>>x[0]>>x[1];
 for(auto &x:W)in>>x[0]>>x[1];
 need(bool(in)); in>>ws; need(in.eof());
 // Bounds used in the range proof. All checks run even with NDEBUG.
 for(int j=0;j<N;j++){
  for(I x:price[j])need(-2000000<=x&&x<=2000000);
  need(-1000*F<=rate[j]&&rate[j]<=0);
  for(auto t:tail[j]) {
   need(t.l>=-100*F&&t.l<=F&&t.h>=-100*F&&t.h<=F);
   need((t.pos==0||t.pos==1)&&(t.past==0||t.past==1));
   if(t.pos)need(t.l<=t.h&&!t.past);
  }
  for(int i=B;i<1000;i++){
   auto t=grid[j][i];need(0<=t.s&&t.s<=2);
   for(I x:{t.l,t.r,t.a,t.b})need(-1000*F<=x&&x<=1000*F);
  }
 }
 for(auto x:G)need(0<=x&&x<=2*F);
 auto interval=[](auto x,I l,I h){need(l<=x[0]&&x[0]<=x[1]&&x[1]<=h);};
 for(auto &x:E)interval(x,0,F+1);
 for(auto &x:R)interval(x,0,F+1);
 for(auto &x:W)interval(x,-10000001,10000001);
}
I constant(const Poly &p){
 I norm=0,curv=0;
 for(int j=1;j<=N;j++){
  need(p[j]>=-100*F&&p[j]<=100*F);
  norm+=abs(p[j]);curv+=abs(p[j])*j*j;
 }
 need(norm<500*F);
 I c=0;
 for(int i=0;i<=6000;i++){
  H s=0;
  for(int j=1;j<=N;j++)s+=H(W[(i*j)%12000][p[j]<0])*p[j];
  c=max(c,(i>=(K==2?2000:2400)?F:0)+I((-s+9999999)/10000000));
 }
 return c+(987*curv+28799999999LL)/28800000000LL;
}
I expval(I x,bool up){
 if(x<=-32*F)return up;
 I n=(max(0LL,-x)+(up?0:999))/1000;
 return (E[n/1000][up]*R[n%1000][up]+(up?F-1:0))/F;
}
// Each bound is a logarithm on the 10^9 scale. Impossible signs
// and unavailable lower bounds use -inf as a tag.
I divup(I x,I y){return x/y+(x%y>0);}
int root(I x){
 need(0<=x&&x<=1000000000000000000LL);
 I r=sqrt(x);need(0<=r&&r<=1000000001);while(r*r>x)--r;while((r+1)*(r+1)<=x)++r;need(r*r<=x && (r+1)*(r+1)>x);return r;
}

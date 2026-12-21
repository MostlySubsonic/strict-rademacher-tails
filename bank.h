#include "setup.h"
using Vec=array<I,2*N>;
struct Mat{I top[N*L]{},low[N*L]{},pen[N*L],neg[N*L]{};};
static thread_local map<pair<int,int>,Mat> tbl;
Mat &seg(int a,int b){
 auto [it,fr]=tbl.try_emplace({a,b});
 Mat &m=it->second;
 if(fr){
  for(int j=0;j<N;j++)for(int l=0;l<L;l++){
    I p=price[j][l],hi[2]={-inf,-inf},lo=inf;
    for(int i=a;i<b;i++){
      auto t=grid[j][i];
      I z=p*i*i,w=p*(i+1)*(i+1),h=max(t.a-z,t.b-w);
      if(t.s!=1)hi[0]=max(hi[0],h);
      if(t.s!=0)hi[1]=max(hi[1],h);
      lo=min({lo,t.l-z,t.r-w});
    }
    int q=j*L+l;
    m.top[q]=max(hi[0],hi[1]);
    m.pen[q]=min(hi[0],hi[1])==-inf?inf:abs(hi[0]-hi[1]);
    m.neg[q]=hi[0]<hi[1];m.low[q]=lo;
  }
 }
 return m;
}
Vec bounds(const Box& box,int cap,int v,int u){
 Mat a;
 fill(a.pen,a.pen+N*L,inf);
 for(auto [x,y,n]:box){
   auto &b=seg(x,y);
   for(int i=0;i<N*L;i++){
     a.top[i]+=n*b.top[i];a.low[i]+=n*b.low[i];
     a.pen[i]=min(a.pen[i],b.pen[i]);a.neg[i]^=(n&1)&b.neg[i];
   }
 }
 cap=min(cap,1+root(u));
 Vec p;
 for(int j=0;j<N;j++){
  auto t=tail[j][cap];
  auto hi=[&](I s){return t.past?0LL:max(divup(t.h*s,cap*cap),divup(rate[j]*s,A));};
  I hv=hi(v),hu=hi(u);
  I lv=-divup(-t.l*v,cap*cap),lu=-divup(-t.l*u,cap*cap);
  I best[2]={0,0},bot=-inf;
  for(int l=0;l<L;l++){
    int i=j*L+l;
    I m=price[j][l]*(A-v),w=price[j][l]*(A-u);
    I h=a.top[i]+max(m+hv,w+hu);
    if(a.pen[i]==inf && t.pos){
       bot=max(bot,a.low[i]+min(m+lv,w+lu));
       best[a.neg[i]^1]=-inf;
    }else{
       I z=h-(t.pos?a.pen[i]:0);
       best[a.neg[i]^1]=min(best[a.neg[i]^1],z);
    }
    best[a.neg[i]]=min(best[a.neg[i]],h);
  }
  for(int s=0;s<2;s++)
    p[2*j+s]=best[s]==-inf?-expval(bot,false):expval(best[s],true);
 }
 return p;
}
// Each file contains just the nonconstant coefficients in millionths.
// The acceptance test below uses only signed integers.
struct Test{I offset; array<I,2*N> weight{};};
vector<Test> bank;
void init(int k){
 load(k,("t"+to_string(k)).c_str());
 ifstream f("cos"+to_string(k)+".txt");
 need(bool(f));
 while((f>>ws) && !f.eof()){
    Test t; Poly p{};
    for(int j=1;j<=N;j++){
       I a;need(bool(f>>a)&&-100000000<=a&&a<=100000000);
       p[j]=1000*a;
       t.weight[2*(j-1)+(a<0)]=abs(a);
    }
    I c=constant(p);need(0<=c&&c<500*F);
    t.offset=(c+1-C)*(F/1000);
    bank.push_back(t);
 }
 need(f.eof()&&!bank.empty());
}
int match(const Vec& p){
 for(int j=0;j<int(bank.size());j++){
    auto &r=bank[j];
    I z=r.offset;
    for(int i=0;i<2*N;i++)z+=r.weight[i]*p[i];
    if(z<=0)return j+1;
 }
 return 0;
}

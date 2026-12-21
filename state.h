#include "bank.h"
constexpr I D=1000;
int cap;
I cutoff,gap=73000;
struct State{
 Box bx;bool stair=false;
 int v=0,u=A,n=0;
 int a[116]{},b[116]{};
 bool empty(){
  n=0;
  int lo=0,hi=0;
  for(auto [x,y,r]:bx){
   need(cap<=x&&x<y&&y<=1000&&0<r&&n+r<=64);
   lo+=x*x*r;hi+=y*y*r;
   while(r--){a[n]=x;b[n++]=y;}
  }
  v=max(v,A-hi);u=min(u,A-lo);
  int g=accumulate(a,a+K,0);
  return v>u||g*D>cutoff-gap||(g+a[K])*D>cutoff;
 }
 I price1(I t,int U)const{
  if(t<0)return F;
  if(U==0)return 0;
  if(t>10000000)t=10000000;
  I x=t*t/U;
  return min(x<A?F/2:x<2*A?F/4:x<3*A?F/8:x<4*A?F/16:F*9/256,G[x>=100*A?10000:root(x)]);
 }
 // The last two singleton thresholds sum to 2*(T-S_{K+1}) > 0.
 // A negative lower bound needs the joint charge even at U=0.
 I lastTwo(I lower,int U)const{
  return lower<0 ? F : 2*price1(lower,U);
 }
 I central(I t,int U)const{
  if(t<=0)return F/2;
  I y=root(t*t+8*D*D*U)+1;
  return F/2-(F/2)*t/y;
 }
 bool top(){
  if(n<K)return false;
  int V=A-inner_product(a,a+K,a,0);
  I t=max({gap,cutoff-D*accumulate(b,b+K,0),a[K]*D});
  I total=central(t,V);
  for(int i=1;i<(1<<K);i++){
   I x=t;
   for(int j=0;j<K;j++)if(i>>j&1)x+=2*D*a[j];
   total+=price1(x,V);
  }
  return total<=C*(1<<(K-1));
 }
 pair<int,int> residual(int m)const{
  return {v+inner_product(a+m,a+n,a+m,0),
          min(A-inner_product(a,a+m,a,0),u+inner_product(b+m,b+n,b+m,0))};
 }
 bool singles(){
  int m=K+3;if(n<m)return false;
  auto [V,U]=residual(m);
  if(U>240000)return false;
  int bound=n==m?cap:b[m];
  int r=accumulate(b,b+m,0);
  I total=F;
  for(int i=0;i<m-2;i++){
   I t=max({0LL,cutoff-D*(r-a[i]-b[i]),D*(a[i]-b[m-1]),
            cutoff+D*a[i]-1-root(D*D*(m-1)*(A-V-a[i]*a[i]))});
   if(!i)t=max(t,cutoff-(m-2)*(1+root(D*D*(A-V)/m)));
   I p=price1(t,U);
   if((K>2&&i==0)||t>=bound*D||t*t>=1LL*A*U)p=min(p,central(t,U));
   total+=p;
  }
  const I lastBound=cutoff-D*(r-a[m-1]-b[m-1]);
  total+=lastTwo(lastBound,U);
  for(int i=1;i<(1<<m);i++){
   int j=__builtin_popcount(i);if(j<2)continue;
   int l=0,h=0,s=0;
   for(int t=0;t<m;t++)if(i>>t&1){l+=a[t];h+=b[t];s+=a[t]*a[t];}
   I x=max({j==2?0LL:gap,cutoff-D*(r-h),cutoff-1-root(D*D*(m-j)*(A-V-s))});
   total+=price1(x+D*l,U);
   if(total>F*(m+2)/2)return false;
  }
  return total<=F*(m+2)/2;
 }
 bool plateau(){
  int m=K+4;
  return n>=m&&D*(accumulate(a+1,a+m,0)-b[0])>cutoff;
 }
 bool rows(int m){
  stair=false;
  if(m<K||m>n||m>14)return false;
  auto [V,U]=residual(m);
  if(U>260000)return false;
  int r=0,l[16],h[16],mult[16],ci[16];
  for(int i=0;i<m;i++){
   if(i==0||a[i]!=a[i-1]||b[i]!=b[i-1]||i==1||i==2||m==6){
    l[r]=a[i];h[r]=b[i];mult[r]=0;ci[r]=i;r++;
   }
   mult[r-1]++;
  }
  I ds[16],z[16],mat[16][16];
  for(int j=0;j<r;j++){
   z[j]=l[j]+h[j];ds[j]=4*(A-V);
   for(int i=0;i<r;i++){
    I p=clamp(z[j],I(2*l[i]),I(2*h[i]));
    mat[j][i]=p*(2*z[j]-p);ds[j]+=mult[i]*mat[j][i];
   }
  }
  // A partition into p disjoint j-sets among the m-f free positions.
  // For p=2 a complement need only leave at most k+1 positive entries.
  int fixed=0,flips=0;
  I limit=0;
  for(int f=0;f<=2;f++)for(int j=1;j<=3;j++){
   if(m-2*j<=K+1 && 2*j<=m && !f && !flips){
    fixed=0;flips=j;
    I c=1;for(int z=1;z<=j;z++)c=c*(m-z+1)/z;
    limit=c*F/2;
   }
   int p=(m-f)/j;
   if(p<3||p*j!=m-f||f*p+j*(p-2)*(p-2)>K*p)continue;
   if(flips && flips<=j)continue;
   fixed=f;flips=j;
   I c=1;for(int z=1;z<=j;z++)c=c*(m-f-z+1)/z;
   limit=divup(c*F*(p-1),p);
  }
  I goal=C*(1<<(m-1)),cost=0,special=0;
  vector<pair<int,int>> list;
  int base=0;I costs[64]{};
  auto go=[&](auto& self,int i,int j,int x,int y,int sq,int cnt,int first,int posTail)->void{
   if(i==r){
    I t=max(cutoff-D*y,cutoff-1-root(D*D*(m-j)*(A-V-sq)));
    for(int k=0;k<r;k++)t=max(t,cutoff-divup(D*(ds[k]-4*sq),4*z[k]));
    t=max(t,(m-j>=K+1?0LL:gap)-D*posTail);
    t+=D*x;
    if(K>2&&m==K+4&&j==1&&first==1)t=max(t,0LL);
    I w=price1(t,U)*cnt;
    cost+=w;if(m==6)costs[first]=w;
    if(flips&&j==flips&&!(first&((1<<fixed)-1)))special+=w;
    if(t<0)base+=2*cnt;
    list.push_back({int(abs(t)),t<0?-cnt:cnt});
    return;
   }
   int f=1;
   for(int d=0;d<=mult[i];d++){
    int pn=ci[i]-j;
    for(int k=0;k<r;k++)ds[k]-=d*mat[k][i];
    self(self,i+1,j+d,x+d*l[i],y+(mult[i]-d)*h[i],sq+d*l[i]*l[i],cnt*f,
         first+(((i<2||m==6)&&d)?1<<i:0),posTail+h[i]*max(0,mult[i]-d-max(0,int(K+1)-pn)));
    for(int k=0;k<r;k++)ds[k]+=d*mat[k][i];
    f=f*(mult[i]-d)/(d+1);
   }
  };
  go(go,0,0,0,0,0,1,0,0);
  if(cost-max(0LL,special-limit)<=goal)return true;
  if(K==2&&m==6){
   vector<int> P;
   for(int i=1;i<64;i++)if(__builtin_popcount(i)==2)P.push_back(i);
   sort(P.begin(),P.end(),[&](int i,int j){return costs[i]>costs[j]||(costs[i]==costs[j]&&i<j);});
   int used=0;
   for(int i:P){
    int j=0;
    for(int k=1;k<64;k*=2)
      if(!((used|i)&k)&&(!j||costs[k]>costs[j]))j=k;
    if(j){used|=j;cost-=max(0LL,costs[j]+costs[i]-F);}
   }
   if(cost<=goal)return true;
  }
  stair=true;sort(list.begin(),list.end());
  I acc=base*F;int peak=base;
  for(auto [t,c]:list){
   base+=c;
   if(base>peak){acc+=2*(base-peak)*price1(t,U);peak=base;}
  }
  return acc<=2*goal;
 }
};

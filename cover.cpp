// Exhaustive construction. Every root, variance branch and multiplicity
// is visited by construction. An unclosed box aborts the process.
#include "state.h"
#include "peaks.h"
#ifdef AUDIT
#include "alternate.h"
#endif

struct Search{
 I nodes=0,edges=0;
 int depth=0;
 array<I,9> visits{};
 vector<I> uses=vector<I>(bank.size());
 int leaf(State &s){
    if(s.empty())return 0;
    if(s.top())return 1;
    if(s.singles())return 2;
    if(K>2&&s.plateau())return 3;
    Vec p=bounds(s.bx,cap,s.v,s.u);
    tighten(p,s.n,s.a,s.b,cap,s.u);
    if(int i=match(p)){
#ifdef AUDIT
        alternate(s,i-1,p);
#endif
        uses[i-1]++;
        return 4;
    }
    if(s.rows(s.n))return 5+s.stair;
    return -1;
 }
 void go(State s,int dep=0){
    need(++nodes<10000000 && dep<96);
    depth=max(depth,dep);
    int t=leaf(s);
    if(t>=0){visits[t]++;return;}
    int cut=-1;I maxw=0;
    for(int i=0;i<int(s.bx.size());i++){
       auto [x,y,m]=s.bx[i];
       I q=(y-x)*(y-x),z=q*q*m;
       if(y-x>1&&z>maxw){cut=i;maxw=z;}
    }
    for(int p:{50000,12500,3200,800,200,50,12,7000,22000,1600,4500,9500,35000})
      if(s.v<p&&p<s.u&&100*maxw<(p%1000==0&&p!=50000?9LL:6400LL)*p*p){
         visits[7]++;edges+=2;
         State a=s;a.u=p;go(a,dep+1);
         s.v=p;go(s,dep+1);return;
      }
    need(cut>=0);
    visits[8]++;
    auto [x,y,n]=s.bx[cut];
    int w=x==cap&&y==1000?352:x==cap&&y==352?226:(x+y)/2;
    need(x<w&&w<y);edges+=n+1;
    for(int i=0;i<=n;i++){
       State a=s;Box &b=a.bx;b.clear();
       for(int j=0;j<int(s.bx.size());j++){
          if(j!=cut)b.push_back(s.bx[j]);
          else{
             if(i)b.push_back({w,y,i});
             if(i<n)b.push_back({x,w,n-i});
          }
       }
       go(std::move(a),dep+1);
    }
 }
};
int main(int argc,char**argv){
 need(argc==2);
 init(stoi(argv[1]));cutoff=T/1000;initrefs();
 cap=K==2?160:125;
 // Controls for strict ties, directed division, a zero cosine bank and
 // a coefficient outside the universally checked range.
 State tie;
 need(tie.price1(0,0)==0 && tie.price1(-1,0)==F);
 need(divup(-7,3)==-2 && divup(-6,3)==-2 && divup(7,3)==3);
 Poly bad{};need(constant(bad)==F&&F+1>C);
 bad[1]=101*F;bool rejected=false;
 try{constant(bad);}catch(const runtime_error &){rejected=true;}
 need(rejected);
 int roots=1+A/(cap*cap);
 vector<Search> all(roots);
 #pragma omp parallel for schedule(dynamic)
 for(int n=0;n<roots;n++){
    State s;if(n)s.bx.push_back({cap,1000,n});
    all[n].go(s);
 }
 Search result;
 for(auto &u:all){
    need(u.nodes==u.edges+1);
    need(accumulate(u.visits.begin(),u.visits.end(),0LL)==u.nodes);
    result.nodes+=u.nodes;result.depth=max(result.depth,u.depth);
    for(int i=0;i<9;i++)result.visits[i]+=u.visits[i];
    for(int i=0;i<int(bank.size());i++)result.uses[i]+=u.uses[i];
 }
 cout<<K<<" "<<roots<<" "<<result.nodes<<" "<<result.depth;
 for(I n:result.visits)cout<<" "<<n;
 cout<<endl;
 for(I n:result.uses)cout<<n<<" ";
 cout<<endl;
}

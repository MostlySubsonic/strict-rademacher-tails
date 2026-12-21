// Regression tests for the live header. Use integer scores, no square roots.
#include "state.h"

void sphere(vector<int> a, int expected, bool tie=false) {
    const int m=K+3;
    need(int(a.size())==m && is_sorted(a.rbegin(),a.rend()));
    need(inner_product(a.begin(),a.end(),a.begin(),0)==A);
    State s;
    for(int x:a) {
        if(s.bx.empty()||s.bx.back().a!=x)s.bx.push_back({x,x+1,1});
        else ++s.bx.back().n;
    }
    need(!s.empty());
    auto [v,u]=s.residual(m);
    need(v==0&&u==0);
    int sum=accumulate(a.begin(),a.end(),0);
    int wins=0;
    for(int i=m-2;i<m;i++){
        I x=sum-2*a[i];
        if(x>0&&x*x>K*A)++wins;
        if(i==m-1)need((x>0&&x*x==K*A)==tie);
    }
    need(wins==expected);
    I L=cutoff+D*a.back();
    for(int i=0;i<m-1;i++)L-=D*(a[i]+1);
    I charge=s.lastTwo(L,u);
    need(charge>=F*wins && charge<=F);
    if(expected==1)need(L<0&&charge==F&&2*s.price1(max(0LL,L),u)==0);
    if(tie)need(s.lastTwo(cutoff-D*(sum-2*a.back()),u)==0);
    if(!tie && expected==0)need(L>=0&&charge==0);
    need(s.singles());
    cout<<"k="<<K<<" last score "<<sum-2*a.back()<<"/1000, pair wins "<<wins
        <<", lower "<<L<<", joint charge "<<charge<<"/"<<F
        <<(tie?" (tie loses, exact bound costs zero)":"")<<"\n";
}
int main(int argc,char**argv) {
    need(argc==2);
    int k=stoi(argv[1]);
    load(k,("t"+to_string(k)).c_str());
    cutoff=T/1000;cap=k==2?160:125;
    State s;
    need(s.lastTwo(-1,0)==F && s.lastTwo(0,0)==0 && s.lastTwo(1,0)==0);
    for(int u:{1,100,240000}){
        need(s.lastTwo(-1,u)==F && s.lastTwo(0,u)==F);
        for(I t:{1LL,1000LL,70000LL,500000LL,1000000LL})
            need(s.lastTwo(t,u)==2*s.price1(t,u) && s.lastTwo(t,u)<=F);
    }
    if(k==2){
        sphere({468,468,468,468,352},1);
        sphere({467,467,467,447,382},1);
        sphere({450,450,450,444,442},0);
    }else if(k==3){
        sphere({432,432,432,432,360,352},1);
    }else{
        sphere({408,408,408,408,352,336,312},1);
        sphere({394,394,394,388,382,368,320},0,true);
    }
}

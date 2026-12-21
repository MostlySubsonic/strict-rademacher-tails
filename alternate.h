// Extra check only. Reprice every accepted Fourier leaf by two-state
// max-plus convolution, one individual coefficient at a time.
struct ArrayDP { I even[N*L],odd[N*L],bottom[N*L]; };
static thread_local map<pair<int,int>,ArrayDP> cacheDP;
const ArrayDP &part(int a,int b){
 auto [it,fresh]=cacheDP.try_emplace({a,b});
 auto &v=it->second;
 if(fresh)for(int j=0;j<N;j++)for(int l=0;l<L;l++){
    I e=-inf,o=-inf,m=inf;
    for(int x=a;x<b;x++){
       Cell t=grid[j][x];
       for(int r=0;r<=1;r++){
          I h=price[j][l]*(x+r)*(x+r);
          I y=(r?t.b:t.a)-h;
          if(t.s==0||t.s==2)e=max(e,y);
          if(t.s==1||t.s==2)o=max(o,y);
          m=min(m,(r?t.r:t.l)-h);
       }
    }
    int ix=j*L+l;v.even[ix]=e;v.odd[ix]=o;v.bottom[ix]=m;
 }
 return v;
}
void alternate(const State &s,int index,const Vec &primary){
 ArrayDP d{};
 fill_n(d.odd,N*L,-inf);
 for(auto b:s.bx){
    const auto &v=part(b.a,b.b);
    for(int n=0;n<b.n;n++)for(int i=0;i<N*L;i++){
       I x=max(d.even[i]+v.even[i],d.odd[i]+v.odd[i]);
       I y=max(d.even[i]+v.odd[i],d.odd[i]+v.even[i]);
       d.even[i]=max(x,-inf);d.odd[i]=max(y,-inf);d.bottom[i]+=v.bottom[i];
    }
 }
 int c=min(cap,root(s.u)+1);
 auto &r=bank[index];
 H score=r.offset;
 for(int j=0;j<N;j++){
   I coef=r.weight[2*j]+r.weight[2*j+1];
   if(!coef)continue;
   bool neg=r.weight[2*j+1]>0;
   auto t=tail[j][c];
   I up=F+1;
   for(int l=0;l<L;l++){
     int i=L*j+l;
     I logmax=-inf,logmin=inf;
     for(int u:{s.v,s.u}){
        I z=price[j][l]*(A-u);
        I top=t.past?0:max(divup(rate[j]*u,A),divup(t.h*u,c*c));
        I best=t.pos?(neg?d.odd[i]:d.even[i]):max(d.odd[i],d.even[i]);
        logmax=max(logmax,best+z+top);
        logmin=min(logmin,d.bottom[i]+z-divup(-t.l*u,c*c));
     }
     I a=logmax < -inf/2 ? -expval(logmin,false) : expval(logmax,true);
     up=min(up,a);
   }
   // Test the angle constraint by squaring integers for each coordinate.
   if(up>0)for(auto &ref:refs){
      if(ref.m>s.n)continue;
      int hcap=0;
      auto raise=[&](I x,I y,int level){
        I P=K==2?6:5;
        I a=x*x*(j+1)*(j+1), b=y*y*(j+1)*(j+1), m=25*P*P*K;
        for(;hcap<12;hcap++){
          I h=55+2*hcap,z=100*level;
          if(b<=(z+h)*(z+h)*m&&(!level||a>=(z-h)*(z-h)*m))break;
        }
      };
      raise(0,c,0);
      for(int i=0;i<s.n&&hcap<12;i++)
         raise(s.a[i],s.b[i],(i<ref.m)+(i<ref.g+ref.f)+(i<ref.g));
      if(hcap<12)up=min(up,ref.clip[j][hcap]);
   }
   need(up<=primary[2*j+neg]);
   score+=H(coef)*up;
 }
 need(score<=0);
}

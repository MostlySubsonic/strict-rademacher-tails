"""Optional forensic comparison. No old file is compiled by proof.py.
Instrument both versions in temporary directories. Compare raw files in full,
using the audit's public preorder format. The two traversals share only the
numerical inputs and instrumentation, never their decisions."""
import os, sys, subprocess, hashlib, tempfile, shutil
from pathlib import Path
review = Path(__file__).resolve().parent
root = review.parent
sys.path[:0] = [str(root/'vendor'), str(root)]
from tables import ctx, write as tables
from directions import write as directions

def require(test, reason):
    if not test: raise RuntimeError(reason)
def sha(path):
    with open(path,'rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
manifest = review/'v2-PROOF.sha256'
require(sha(manifest)=='767b0b96d15d1ebf130970d608d6154ccf4e0407aabc6b62b0befc85b1d1869d','baseline manifest')
baseline = {line[66:]:line[:64] for line in manifest.read_text().splitlines()}
for n in baseline:
    if n.startswith('vendor/') or n.endswith('.h') or n in ['cover.cpp','tables.py','directions.py','expected.log','cos2.txt','cos3.txt','cos4.txt']:
        require(sha(review/'v2-state.txt' if n=='state.h' else root/n)==baseline[n],n)
require(sha(root/'state.h')=='5ff86db653744c59020b151f6af90ef026066275f33436276eb656f6de930016','v2.1 state')
ref = {2:'9e363d5e87c78ffebc1b0eef119d7fe99ee33b895ca013196c25e02acc170c61',
       3:'8ac848bf2841c047c688c62e9dd2c44fd70e77dac289fd9ad84fe1deb4271be3',
       4:'6cde3eaf6d63b0fe0b0a45451fb7599780bc95702d98ae04afff9f1a3ff28770'}
def instrument():
    s = (root/'cover.cpp').read_text()
    def sub(x,y):
        nonlocal s
        require(s.count(x)==1,'ambiguous edit '+x)
        s=s.replace(x,y)
    # Each root owns its own byte sequence. Do not recompute prices or labels.
    sub('struct Search{',r'''struct Search{
    vector<char> bytes;
    I queries=0, zeroEnergy=0, changedCase=0, negative=0;
    void record(const State& s,int tag,const Vec* terms=nullptr){
      auto put=[&](uint64_t x,int length){
         for(int i=0;i<length;i++,x>>=8)bytes.push_back(char(x&255));
      };
      put(tag,1);put(s.v,4);put(s.u,4);put(s.n,1);
      for(int i=0;i<s.n;i++){put(s.a[i],2);put(s.b[i],2);}
      if(terms){
        const Test& w=bank.at(tag-128);
        put(w.offset,8);
        for(int i=0;i<N;i++){
          I cost=(*terms)[2*i+(w.weight[2*i+1]>0)];
          need(-F-10<=cost&&cost<=F+10);
          put(cost,4);
        }
      }
      // Independent reconstruction at every visit that reaches the price.
      int m=K+3;
      if(tag>1 && s.n>=m){
        I u1=A,u2=s.u,lower=cutoff+D*s.a[m-1];
        for(int i=0;i<s.n;i++){
          if(i<m)u1-=I(s.a[i])*s.a[i];else u2+=I(s.b[i])*s.b[i];
          if(i<m-1)lower-=D*s.b[i];
        }
        I upper=min(u1,u2);
        need(upper>=0);
        if(upper<=240000){
          queries++;
          zeroEnergy+=upper==0;
          negative+=lower<0;
          changedCase+=(upper==0&&lower<0);
        }
      }
    }''')
    sub('uses[i-1]++;','record(s,127+i,&p);uses[i-1]++;')
    sub('visits[t]++;','if(t!=4)record(s,t);visits[t]++;')
    for i in [7,8]:
        sub('visits[%d]++;'%i,'record(s,%d);visits[%d]++;'%(i,i))
    sub(' Search result;',r''' ofstream dump("trace",ios::binary);
 I tests=0,zeros=0,changed=0,negative=0;
 for(auto &tree:all){
   dump.write(tree.bytes.data(),tree.bytes.size());
   tests+=tree.queries;zeros+=tree.zeroEnergy;changed+=tree.changedCase;negative+=tree.negative;
 }
 dump.close();need(bool(dump));
 cerr<<"pair charges="<<tests<<" negative L="<<negative<<" U=0="<<zeros<<" affected="<<changed;
 need(changed==0);
 Search result;''')
    return s
def compare(a,b):
    h=hashlib.sha256()
    with a.open('rb') as x,b.open('rb') as y:
        while True:
            block=x.read(1<<20)
            require(block==y.read(1<<20),'trace mismatch')
            if not block: break
            h.update(block)
    return h.hexdigest()

def run():
    with tempfile.TemporaryDirectory(dir=root) as t:
        base=Path(t)
        env=dict(os.environ, TMPDIR=t, OMP_NUM_THREADS=str(min(8,len(os.sched_getaffinity(0)))))
        paths=[base/'v2',base/'v21']
        for d in paths:
            d.mkdir()
            (d/'trace.cpp').write_text(instrument())
            for name in baseline:
                if name.endswith('.h'):
                    f=review/'v2-state.txt' if d==paths[0] and name=='state.h' else root/name
                    shutil.copyfile(f,d/name)
        expected=(root/'expected.log').read_text().splitlines()
        for bits in [160,224]:
            ctx.prec=bits
            for d in paths:
                opts=['-DAUDIT'] if bits==224 else []
                subprocess.run(['g++','-std=c++17','-O3','-march=native','-fopenmp',*opts,
                                'trace.cpp','-o','record'],cwd=d,env=env,check=True)
            for k in [2,3,4]:
                for prefix,gen in [('t',tables),('rdata',directions)]:
                    name=prefix+str(k)
                    with (paths[0]/name).open('w') as f: gen(k,f)
                    shutil.copyfile(paths[0]/name,paths[1]/name)
                logs=[]
                for d in paths:
                    name='cos%d.txt'%k
                    shutil.copyfile(root/name,d/name)
                    job=subprocess.run(['./record',str(k)],cwd=d,env=env,check=True,capture_output=True,text=True)
                    require([l.rstrip() for l in job.stdout.splitlines()]==expected[2*k-4:2*k-2],'totals')
                    logs.append(job.stderr)
                require(logs[0]==logs[1],'conditional trace statistics')
                a,b=(d/'trace' for d in paths)
                fingerprint=compare(a,b)
                if bits==160:require(fingerprint==ref[k],'audit trace')
                print(bits,'bits k =',k,'byte-identical',a.stat().st_size,'bytes',fingerprint,logs[0],flush=True)
if __name__=='__main__':run()

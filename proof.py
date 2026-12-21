"""Self-contained mathematical check. The additional audit uses a second
signed product algorithm and fresh, higher-precision interval tables."""
from pathlib import Path
import hashlib,os,sys,subprocess,tempfile,shutil
R=Path(__file__).resolve().parent

def demand(ok,msg):
    if not ok:raise SystemExit(msg)
def digest(p):
    with open(p,'rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def hashes(path):
    for line in (R/path).read_text().splitlines():
        h,name=line.split('  ',1)
        demand(digest(R/name)==h,'checksum mismatch '+name)
def run(audit):
    hashes('PROOF.sha256')
    sys.path[:0]=[str(R/'vendor'),str(R)]
    import flint,tables,directions,singleton,obstruction,frequencies,controls,repair_checks
    demand(flint.__version__=='0.9.0','wrong python-flint')
    controls.run()
    repair_checks.run()
    obstruction.run()
    frequencies.run()
    for k,stats in [(3,dict(direct=583,split=219,passage=196,intersect=20,attach=11)),
                    (4,dict(direct=230,split=70,passage=231))]:
        demand(singleton.check(k)==stats,'singleton totals changed')
    # Mutation controls on the matching input and the loss comparison.
    try:directions.orbit(3,[1]*8,2,[set(),set()],[1,1])
    except ValueError:pass
    else:raise SystemExit('false matching accepted')
    demand(2*7**2+2**2==102 and
            2**2*16<102 and 16**2*4>9*102 and 12**2*4<9*102 and 2*350<1000,
            'false comparison control')
    expected=(R/'expected.log').read_text().splitlines()
    demand(len(expected)==6,'unexpected report size')
    with tempfile.TemporaryDirectory(dir=R) as tmp:
        t=Path(tmp)
        env=dict(os.environ,TMPDIR=tmp,OMP_NUM_THREADS=str(min(8,len(os.sched_getaffinity(0)))))
        subprocess.run(['g++','-std=c++17','-O2','-I',R,R/'review/charge.cpp',
                        '-o',t/'charge'],env=env,check=True)
        for precision in ([160,224] if audit else [160]):
            print('Arb precision',precision,'bits',flush=True)
            flint.ctx.prec=precision
            flags=['-DAUDIT'] if precision==224 else []
            subprocess.run(['g++','-std=c++17','-O3','-march=native','-fopenmp',*flags,
                            R/'cover.cpp','-o',t/'check'],env=env,check=True)
            for k in (2,3,4):
                f='cos%d.txt'%k
                shutil.copyfile(R/f,t/f)
                with open(t/('t%d'%k),'w') as out:tables.write(k,out)
                if precision==160:
                    subprocess.run([t/'charge',str(k)],cwd=t,env=env,check=True)
                with open(t/('rdata%d'%k),'w') as out:m=directions.write(k,out)
                demand(m==[0,0,1,38,33][k],'projection count')
                report=subprocess.check_output([t/'check',str(k)],cwd=t,env=env,text=True)
                rows=[s.rstrip() for s in report.splitlines()]
                demand(rows==expected[2*k-4:2*k-2],'cover discrepancy '+report)
                print(rows[0],flush=True)
                uses=list(map(int,rows[1].split()))
                demand(len(uses)==[0,0,20,65,50][k] and min(uses)>0
                       and sum(uses)==int(rows[0].split()[8]),'polynomial tally')
            if precision==224:print('Second sign calculation and angle checks OK',flush=True)
    print('PASS. Three strict endpoints, arbitrary finite lengths. External computation.',flush=True)

if __name__=='__main__':run('--audit' in sys.argv)

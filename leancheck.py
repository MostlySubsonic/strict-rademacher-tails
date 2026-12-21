"""Rebuild the project only from source. No solver or proof search executable is called."""
import os,re,subprocess,tempfile
from pathlib import Path

ROOT=Path(__file__).resolve().parent
MODULES="""Bridge Statement Witness Basic Rows Stop Reduce Integer Floor Moment
Account Geometry Powers Fourier Controls Bins Conditional Central Strip Scaled
Cover Specification Signed Rules Projection Knots Audit Joint Repairs""".split()
ALLOWED="depends on axioms: [propext, Classical.choice, Quot.sound]"

def run():
    os.chdir(ROOT)
    lean=ROOT/'runtime/lean/bin/lean'
    with tempfile.TemporaryDirectory(dir=ROOT) as d:
        out=Path(d)
        (out/'formal').mkdir()
        env={'PATH':'/usr/bin:/bin','LEAN_PATH':d+':'+str(ROOT/'runtime/mathlib'),
             'LANG':'C.UTF-8','LEAN_NUM_THREADS':'2','TMPDIR':d}
        print(subprocess.check_output([lean,'--version'],env=env,text=True).strip(),flush=True)
        count=0
        for name in MODULES:
            path=Path('formal',name+'.lean')
            if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b',path.read_text()):
                raise SystemExit('source guard '+str(path))
            job=subprocess.run([lean,'-o',out/path.with_suffix('.olean'),path],env=env,
                               capture_output=True,text=True)
            report={'Bridge':'expected.txt','Audit':'audit.txt','Joint':'joint.txt',
                    'Repairs':'repairs.txt'}.get(name)
            expect=(path.parent/report).read_text() if report else ''
            if job.returncode or job.stdout!=expect or job.stderr:
                print(job.stdout,job.stderr,flush=True)
                raise SystemExit('Lean build or report mismatch '+str(path))
            if report:
                lines=[s for s in job.stdout.splitlines() if 'depends on axioms' in s]
                if not all(s.endswith(ALLOWED) for s in lines):
                    raise SystemExit('axiom mismatch '+name)
                count+=len(lines)
                print(job.stdout,flush=True)
        # Reject mutations of the public statement and a false count in the kernel.
        spec=Path('formal/Specification.lean').read_text().split('theorem lower')[0]
        for a,b in [('t < ∑ i','t ≤ ∑ i'),('9/256','8/256')]:
            mutant=out/'Wrong.lean'
            mutant.write_text(spec.replace(a,b,1)+'\nend\nend Specification\n')
            job=subprocess.run([lean,mutant],env=env,capture_output=True,text=True)
            if not job.returncode or 'type mismatch' not in job.stdout or 'target = HP.Conjecture61' not in job.stdout:
                raise SystemExit('failed statement rejection '+a)
        mutant.write_text('import formal.Integer\nexample : HP.hits 2 8 0 (List.replicate 8 1) 0 = 37 := by decide\n')
        job=subprocess.run([lean,mutant],env=env,capture_output=True,text=True)
        if not job.returncode or 'is false' not in job.stdout:
            raise SystemExit('failed tie count rejection')
        print('Lean rejected inclusive event, wrong budget and tie count',flush=True)
        mutant.write_text('import formal.Repairs\n'
                           'example (p : ℕ) (h : 1 ≤ p) : 1/(p:ℝ) ≤ 1/2 := (HP.groupWeight p h).2.1\n')
        job=subprocess.run([lean,mutant],env=env,capture_output=True,text=True)
        if not job.returncode or 'type mismatch' not in job.stdout or '2 ≤ p' not in job.stdout:
            raise SystemExit('failed one-group rejection')
        print('Lean rejected weakening the partition hypothesis to one group',flush=True)
        if count != 74:
            raise SystemExit('missing axiom report')
        print('Lean build OK.',len(MODULES),'modules,',count,'reports. Analytic and cover obligations remain.',flush=True)

if __name__=='__main__':run()

"""Reproduce the Lean kernel certificates using Lean 4.19.0 and Mathlib v4.19.0.
Run with: MATHLIB_DIR=/absolute/path/to/mathlib JOBS=6 python3 portable_build.py
The Mathlib checkout must have its cache downloaded (lake exe cache get Mathlib).
Deletes this project's local .oleans before a fresh build; never uses native_decide.
"""
import os,pathlib,subprocess,re,sys,concurrent.futures as cf
root=pathlib.Path(__file__).resolve().parent
mathlib=pathlib.Path(os.environ['MATHLIB_DIR']).resolve()
jobs=int(os.environ.get('JOBS','4'))
version=subprocess.check_output(['lean','--version'],text=True)
assert '4.19.0' in version,version
env=os.environ.copy()
p=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=mathlib,text=True).strip()
env['LEAN_PATH']=str(root)+':'+':'.join(str((mathlib/pathlib.Path(x)).resolve()) if not x.startswith('/') else x for x in p.split(':'))
files={f.stem:f for f in root.glob('*.lean')}
deps={n:set(re.findall(r'^import (\w+)',f.read_text(),re.M))&files.keys() for n,f in files.items()}
logs=root/'logs';logs.mkdir(exist_ok=True)
for f in root.glob('*.olean'):f.unlink()
def build(n):
    f=files[n]; log=logs/(n+'.txt')
    with log.open('w') as w:
        subprocess.run(['lean','--root='+str(root),'-o',str(root/(n+'.olean')),str(f)],env=env,cwd=mathlib,stdout=w,stderr=subprocess.STDOUT,check=True)
    s=log.read_text()
    assert 'sorryAx' not in s and 'uses ‘sorry’' not in s and 'uses \'sorry\'' not in s, (n,s)
    print(n,'OK',flush=True)
done=set()
with cf.ThreadPoolExecutor(max_workers=jobs) as ex:
    pending={}
    while len(done)<len(files):
        for n in files:
            if len(pending)>=jobs:break
            if n not in done and n not in pending.values() and deps[n]<=done:pending[ex.submit(build,n)]=n
        assert pending, 'cycle in imports'
        finished,_=cf.wait(pending,return_when=cf.FIRST_COMPLETED)
        for f in finished:
            n=pending.pop(f);f.result();done.add(n)
print('SUCCESS:',len(done),'modules; Lean',version.strip())

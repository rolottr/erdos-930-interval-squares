"""Small direct cross-check and optional full replay. Use a private working directory."""
import math, pathlib, subprocess, sys, tempfile
from check import HERE, need, control

def brute(N,k):
    blocks=[]
    for a in range(1,N+1):
        for b in range(a+k-1,N+1):
            blocks.append((a,b,math.prod(range(a,b+1))))
    found=set()
    for a,b,x in blocks:
        for c,d,y in blocks:
            if b<c and math.isqrt(x*y)**2==x*y:
                found.add((a,b,c,d))
    return found

def run(binary,n,k):
    trial=subprocess.run([binary,str(n),str(k)],text=True,check=True,capture_output=True)
    print(trial.stderr.strip())
    hits=set()
    for line in trial.stdout.splitlines():
        a,b,c,d=map(int,line.split())
        need(0<a<=b<c<=d<=n and min(b-a+1,d-c+1)>=k,"coordinates")
        v=math.prod(range(a,b+1))*math.prod(range(c,d+1))
        need(math.isqrt(v)**2==v,"square")
        hits.add((a,b,c,d))
    return hits

def same(a,b):
    need(a==b,"different hit sets")

with tempfile.TemporaryDirectory(dir=".") as name:
    temp=pathlib.Path(name).resolve()
    for collide in [False, True]:
        source=(HERE/"two.cpp").read_text()
        if collide:
            source=source.replace("U mix(U x){","U mix(U x){return 0;")
            need("return 0;" in source,"mutation")
        (temp/"two.cpp").write_text(source)
        binary=temp/"two"
        subprocess.run(["g++","-O3","-std=c++17",temp/"two.cpp","-o",binary],check=True)
        for k in [2,3,4,5]:
            ref=brute(52,k)
            actual=run(binary,52,k)
            same(actual,ref)
            if k==2:control("missing pair",lambda:same(actual-{(1,2,8,9)},ref))
        if not collide:
            need((33,36,1680,1683) in run(binary,2000,4),"length-four pair")
            if "--full" in sys.argv:
                print("full two-interval experiment")
                print(sorted(run(binary,8000000,5)))
print("comparisons complete")

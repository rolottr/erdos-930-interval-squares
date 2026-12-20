"""Python 3.10+ standard library. Run with or without -O from any directory."""
from pathlib import Path
import math, json, hashlib
HERE = Path(__file__).resolve().parent
def need(test, why):
    if not test:
        raise ValueError(why)
def control(name, f):
    try:
        f()
    except ValueError as exc:
        print("rejected", name, str(exc))
        return
    raise RuntimeError("negative control accepted: "+name)
def check_statement(t):
    src=(HERE/"930.lean.txt").read_bytes()
    need(hashlib.sha256(src).hexdigest()=="509d6f8a3732545f8e0576868dcdadc6182213974f62d6bea06f919edb352bb8","pin")
    s=src.decode()
    defn=s[s.index("def IsPower"):].split("\n\n")[0]
    goal=s.split("theorem erdos_930 :")[1].split(" := by")[0]
    need("\n"+defn+"\n\n" in t and "\ndef Question : Prop :="+goal+"\n\n" in t,"literal extraction")
def validate(r,d,pairs,z,e=2):
    need(type(r)==type(d)==type(z)==type(e)==int and r>0 and d>0 and e>=2 and z>=0,"domain")
    need(len(pairs)==r,"count")
    end=0
    pieces=[]
    for a,b in pairs:
        need(type(a)==type(b)==int and end<a,"positive ordered disjoint")
        need(b-a+1>=d,"length")
        pieces.append(math.prod(range(a,b+1)))
        end=b
    value=math.prod(pieces)
    need(value==z**e,"power")
    need(e!=2 or math.isqrt(value)==z,"root")
    return value
def small():
    txt=(HERE/"Proof/Statement.lean").read_text()
    check_statement(txt)
    control("type mutation",lambda: check_statement(txt.replace("i < j","i ≤ j")))
    cases=json.loads((HERE/"certificates.json").read_text())
    target=[8,9,11,11,11,12,12,12,13,13,13,13,13,13]
    need(set(cases)=={str(r) for r in range(3,17)},"indices")
    lean=(HERE/"Proof/Examples.lean").read_text()
    for r,goal in enumerate(target,3):
        d,pairs,z=cases[str(r)]
        need(d==goal,"claimed minimum")
        v=validate(r,d,pairs,z)
        part=", ".join(f"({a},{b})" for a,b in pairs)
        need(f": SquareFamily {r} {d} :=\n  certificate [{part}]\n    {d} {z}\n" in lean,"Lean certificate")
        print(r,d,pairs,"root",z,"product",v)
    d,pairs,z=cases["3"]
    a,b=pairs[0]
    control("order", lambda:validate(3,d,pairs[::-1],z))
    control("overlap", lambda:validate(3,d,[[a,pairs[1][0]],*pairs[1:]],z))
    control("zero", lambda:validate(3,d,[[0,b],*pairs[1:]],z))
    control("short", lambda:validate(3,d+1,pairs,z))
    control("empty", lambda:validate(3,d,[[a,a-1],*pairs[1:]],z))
    control("loss", lambda:validate(3,d,pairs[1:],z))
    control("root", lambda:validate(3,d,pairs,z+1))
    control("exponent", lambda:validate(3,d,pairs,z*z,1))
    control("extra factor",lambda:validate(3,d,[[a,b+1],*pairs[1:]],z))
    validate(1,1,[[1,1]],1)
    validate(2,2,[[1,2],[8,9]],12)
    validate(2,4,[[33,36],[1680,1683]],3361826160)
    need(math.prod(range(1,1))==1,"empty product")
    need(1**2==1 and 0**2==0,"power convention")

def grid(r,d):
    # Independent constructive implementation using a basis of columns.
    n=2*r*d
    cells=[0]*(2*r)
    composite=bytearray(n+1)
    count=0
    for p in range(2,n+1):
        if composite[p]:continue
        bit=1<<count
        count+=1
        power=p
        while power<=n:
            for x in range(power,n+1,power):
                composite[x]=1
                cells[(x-1)//d]^=bit
            power*=p
    need(count<=r,"prime count")
    basis={}
    total=0
    for i,x in enumerate(cells):
        total^=x
        mask=1<<i
        while x:
            t=x.bit_length()
            if t not in basis:
                basis[t]=(x,mask)
                break
            v,m=basis[t]
            x^=v
            mask^=m
    chosen=(1<<(2*r))-1
    while total:
        v,m=basis[total.bit_length()]
        total^=v
        chosen^=m
    surplus=chosen.bit_count()-r
    need(surplus>=0,"size")
    parts=[]
    for a in range(0,2*r,2):
        bits=(chosen>>a)&3
        if bits==3 and surplus:
            surplus-=1
            parts.append([a*d+1,(a+2)*d])
        else:
            for j in (a,a+1):
                if chosen>>j&1:
                    parts.append([j*d+1,(j+1)*d])
    need(surplus==0 and all(b<=n and b-a+1 in (d,2*d) for a,b in parts),"packing")
    # Use a balanced product to derive a candidate root and direct products to check it.
    def tree(nums):
        while len(nums)>1:
            nums=[a*b for a,b in zip(nums[::2],nums[1::2])]+(nums[-1:] if len(nums)%2 else [])
        return nums[0]
    value=tree([math.prod(range(a,b+1)) for a,b in parts])
    z=math.isqrt(value)
    validate(r,d,parts,z)
    print("grid",r,d,"pi",count,"rank",len(basis),"selected",chosen.bit_count(),"bits",value.bit_length())
if __name__=="__main__":
    small()
    control("grid hypothesis",lambda:grid(2,5))
    for r,d in [(2,1),(200,3),(2000,4),(9000,5)]: grid(r,d)
    print("checks complete")

#!/usr/bin/env python3
from pathlib import Path
import sys, hashlib
from fractions import Fraction
import numpy as np
if len(sys.argv) != 3:
    sys.exit('Usage: python generate_packed.py EXTRACTED_ORIGINAL_PACKAGE OUTPUT_DIRECTORY')
PKG=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
out.mkdir(parents=True,exist_ok=True)
def require(condition):
    if not condition:
        raise RuntimeError('Certificate generator consistency check failed')
sys.path.insert(0,str(PKG))
from verify_certificate import build_exact_polynomials
P=PKG/'certificate.npz'
require(hashlib.sha256(P.read_bytes()).hexdigest()=='ee4faf41ff53d3d87ac00da6e7cc814051c0f7aaa38ce90d9134a8ee26b84d16')
a=np.load(P)
_, r2,n,m,r4,*_=build_exact_polynomials()
Q=30000; C=65536; K=49
def pack_dict(p,r,bits):
    size=r*2*(1+K+K*K)+1
    result=[]
    for part in range(2):
        # signed digits represented as difference of two nonnegative packed integers
        pos=bytearray(size*(bits//8)); neg=bytearray(len(pos))
        for k,v in p.items():
            c=v[part]
            require(int(c)==c)
            c=int(c)
            t=(k[0]+r)+K*(k[1]+r)+K*K*(k[2]+r)
            require(0<=t<size)
            if c:
                target=pos if c>0 else neg; i=t*(bits//8)
                target[i:i+bits//8]=abs(c).to_bytes(bits//8,'little')
        result.append(int.from_bytes(pos,'little')-int.from_bytes(neg,'little'))
    return tuple(result)
def chunk(x,bits):
    if x==0:return '0'
    if bits<=8192:return '0x'+format(x,'x')
    mid=(bits//2//8192)*8192
    if not mid:mid=bits//2
    return f'(join {mid} {chunk(x>>mid,bits-mid)} {chunk(x&((1<<mid)-1),mid)})'
def lean_int(x):
    if x==0:return '0'
    a=abs(x)
    return ('-' if x<0 else '')+'(Int.ofNat '+chunk(a,a.bit_length())+')'
def gi(x):return '⟨'+lean_int(x[0])+',\n'+lean_int(x[1])+'⟩'
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def digit(z,t,bits):
    B=1<<bits
    if t:z=(z+(1<<(bits*t-1)))>>(bits*t)
    return (z+B//2)%B-B//2
def cc(p,r,bits):return tuple(digit(x,r*(1+K+K*K),bits) for x in p)
def lit(v):return f'({v[0]}, {v[1]})'
def tree_expr(p,r,part):
    maxab=max(abs(v[part]) for v in p.values())
    bits=max(2, int(maxab).bit_length()+1)
    rows=[]
    for z in range(-r,r+1):
        for y in range(-r,r+1):
            vals=[int(p.get((x,y,z),(0,0))[part]) for x in range(-r,r+1)]
            if not any(vals): continue
            raw=sum((v % (1<<bits)) << (bits*i) for i,v in enumerate(vals))
            rows.append(((y+r)*K+(z+r)*K*K, f'(.block {2*r+1} {bits} 0x{raw:x})'))
    def rec(rows):
        if not rows:return '.zero'
        if len(rows)==1:return rows[0][1]
        mid=len(rows)//2
        return f'(.join {rows[mid][0]-rows[0][0]} {rec(rows[:mid])} {rec(rows[mid:])})'
    if not rows:return '.zero'
    t=rec(rows)
    if rows[0][0]:t=f'(.join {rows[0][0]} .zero {t})'
    return t
terms=[]
for j,name in enumerate(['G1','G2','G3','H']):
    bits=80 if j<3 else 136
    weights=n[j] if j<3 else m
    sqw=r2 if j<3 else r4
    r=2 if j<3 else 3
    sr=2 if j<3 else 4
    rawr=a[name+'_re']; rawi=a[name+'_im']; dct={tuple(i-22 for i in k):(int(rawr[k]),int(rawi[k])) for k in np.ndindex((45,45,45))}
    cd=pack_dict(dct,22,bits)
    linear={k:tuple(int(x*Q**r) for x in v) for k,v in weights.items()}
    square={k:tuple(int(x*Q**sr) for x in v) for k,v in sqw.items()}
    w=pack_dict(linear,r,bits); sw=pack_dict(square,sr,bits)
    ar=a[name+'_re'].astype(np.int64); ai=a[name+'_im'].astype(np.int64)
    lc=(0,0); qc=(0,0)
    def add(x,y): return (x[0]+y[0],x[1]+y[1])
    for k,c in linear.items():
        idx=tuple(22-t for t in k)
        lc=add(lc,mul(c,(int(ar[idx]),int(ai[idx]))))
    for k,c in square.items():
        kk=tuple(-t for t in k)
        first=[]; second=[]
        for t in kk:
            lo=max(-22,t-22); hi=min(22,t+22)
            first.append(slice(lo+22,hi+23)); second.append(slice(t-hi+22,t-lo+23))
        aa=ar[tuple(first)]; ab=ai[tuple(first)]
        ba=ar[tuple(second)][::-1,::-1,::-1]; bb=ai[tuple(second)][::-1,::-1,::-1]
        M=max(int(np.max(np.abs(z))) for z in [aa,ab,ba,bb])
        require(2*int(aa.size)*M*M < 2**63)
        sq=(int(np.sum(aa*ba-ab*bb,dtype=np.int64)),int(np.sum(aa*bb+ab*ba,dtype=np.int64)))
        qc=add(qc,mul(c,sq))
    require(lc[1]==0 and qc[1]==0)
    linear_l1=sum(abs(x)+abs(y) for x,y in linear.values()); square_l1=sum(abs(x)+abs(y) for x,y in square.values())
    cert_l1=sum(abs(x)+abs(y) for x,y in dct.values())
    require(linear_l1*cert_l1<2**(bits-2) and square_l1*cert_l1**2<2**(bits-2))
    print(name,'linear',lc,'quadratic',qc,'bits',bits,'certL1',cert_l1,flush=True)
    terms.append((lc[0],qc[0],r,sr))
    with open(out/f'Packed{name}.lean','w') as f:
        f.write(f'''import PackedBasic
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Mazya43Packed.{name}
/-! Deterministically generated from the deposited certificate data, checked
SHA-256: ee4faf41ff53d3d87ac00da6e7cc814051c0f7aaa38ce90d9134a8ee26b84d16.
Frequency radix 49, balanced integer coefficient radix 2^{bits}. -/
def certificate : GI := {gi(cd)}
def linearWeight : GI := {gi(w)}
def squareWeight : GI := {gi(sw)}
theorem linear_value :
  constantCoeff {bits} {r+22} (linearWeight.mul certificate) =
  ⟨{lc[0]}, {lc[1]}⟩ := by decide +kernel
theorem square_value :
  constantCoeff {bits} {sr+44} (squareWeight.mul (certificate.mul certificate)) =
  ⟨{qc[0]}, {qc[1]}⟩ := by decide +kernel
#print axioms linear_value
#print axioms square_value
end Mazya43Packed.{name}
''')
    with open(out/f'Witness{name}.lean','w') as f:
        f.write(f'''import Packed{name}
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Mazya43Packed.{name}
''')
        for vname,p,rad in [('certificate',dct,22),('linearWeight',linear,r),('squareWeight',square,sr)]:
            for part,suff in enumerate(['Re','Im']):
                f.write(f"def {vname}{suff} : Tree := {tree_expr(p,rad,part)}\n")
                f.write(f"theorem {vname}{suff}_packs : treePack {bits} {vname}{suff} = {vname}.{suff.lower()} := by decide +kernel\n")
                f.write(f"theorem {vname}{suff}_shape : treeShape {rad} 0 {vname}{suff} = true := by decide +kernel\n")
            vl1=sum(abs(x)+abs(y) for x,y in p.values())
            f.write(f"theorem {vname}_bound : treeBound {vname}Re + treeBound {vname}Im = {vl1} := by decide +kernel\n")
        for vname in ['certificate','linearWeight','squareWeight']:
            for suff in ['Re','Im']:f.write(f'#print axioms {vname}{suff}_packs\n#print axioms {vname}{suff}_shape\n')
            f.write(f'#print axioms {vname}_bound\n')
        f.write(f'end Mazya43Packed.{name}\n')
total=sum((2*Fraction(l,Q**r*C)-Fraction(q,Q**sr*C*C) for l,q,r,sr in terms),Fraction())
target=Fraction(364124663688583479446684197,48318382080000000000000000)
require(total==target)
print('L=',total,'gap=',total-Fraction(752076693,100000000),flush=True)

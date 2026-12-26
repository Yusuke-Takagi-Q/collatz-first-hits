"""Exact integer checks for the signed comparison to ordinary-clock transfer."""
from collections import defaultdict
from functools import lru_cache
from math import sqrt,log

@lru_cache(None)
def tree(h,x):
    if h==0:return ((x,0),)
    rows=list(tree(h-1,2*x))
    if x%3==2:
        rows.extend((y,j+1) for y,j in tree(h-1,(2*x-1)//3))
    return tuple(rows)

def forward(x,h):
    j=0
    for _ in range(h):
        if x%2==1:
            j+=1
            x=3*x+1
        x//=2
    return (x,j)

def test():
    if not __debug__:raise RuntimeError("Assertions required")
    q=(sqrt(21)-3)/2
    assert 791/1000<q<792/1000 and 792**63*4**50<3**50*1000**63
    assert 3**4*792**19<1000**19 and 1091**8>2*1000**8
    print('q, p, gamma',q,1-q,1/q)
    print('lower bound on entropy margin per step',
          .4995*1.26*log(1/.792)-.5005*.26*log(3)-log(4/3)/2000)
    shifts=0
    identities=0
    for x in range(-5,6):
        for h in range(12):
            previous=defaultdict(int)
            following=defaultdict(int)
            a=tree(h,x)
            assert len(set(y for y,_ in a))==len(a)
            for y,j in a:
                assert forward(y,h)==(x,j)
                for d in (1,2,3,4):
                    previous[j,d,y%3**d]+=1
            for y,j in tree(h+1,x):
                for d in (1,2,3):
                    following[j,d,y%3**d]+=1
            for j in range(h+1):
                for t in (-3,-1,1,2):
                    assert sorted(y+(2**h)*t for y,i in a if i==j)==sorted(
                        y for y,i in tree(h,x+3**j*t) if i==j)
                    shifts+=1
                for d in (1,2,3):
                    M=3**d
                    for r in range(2,3*M,3):
                        s=((2*r-1)//3)%M
                        assert following[j+1,d,s]==previous[j+1,d,s*pow(2,-1,M)%M]+previous[j,d+1,r]
                        identities+=1
        tree.cache_clear()
    print('root translations',shifts,'lift identities',identities)
    # Enumerate all shortcut paths up to a bound on ordinary time, grouping by cost.
    levels=[set() for _ in range(39)]
    def visit(k,x):
        assert x not in levels[k]
        levels[k].add(x)
        if k+1<len(levels):visit(k+1,2*x)
        if k+2<len(levels) and x%3==2:visit(k+2,(2*x-1)//3)
    visit(0,4)
    layer={4}
    for k,row in enumerate(levels):
        assert row==layer
        if k+2<len(levels):
            assert len(levels[k+2])==len(levels[k+1])+sum(y%3==2 for y in row)
        layer={2*x for x in layer}|{(x-1)//3 for x in layer if x>4 and x%6==4}
    print('ordinary first-hit sets exactly matched from n=2 through n=40')
    # Prefix substitution on a full residue system. Ordinary time includes the extra odd ticks.
    for h in range(1,13):
        seen=set()
        for x in range(1,2**h+1):
            y,j=forward(x,h)
            z=x
            for _ in range(h+j):z=z//2 if z%2==0 else 3*z+1
            assert z==y
            assert forward(x+2**h,h)==(y+3**j,j)
            if forward(x+1,h)==(y,j):
                assert forward(x+1+2**h,h)==(y+3**j,j)
            bits=tuple(forward(x,i)[0]%2 for i in range(h))
            seen.add(bits)
        assert len(seen)==2**h
    print('parity cylinders and coalescence check through length 12')
if __name__=='__main__':test()


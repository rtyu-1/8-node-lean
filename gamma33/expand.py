"""Expand Appendix D into untrusted instructions for the Lean kernel.

Every inequality and equality is rebuilt in Lean, including graph
automorphisms, information recovery and the final integer cancellation.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import json
from math import lcm
from pathlib import Path
import sys

from verify_pair22_end_to_end import (
    DEMANDS, EDGES, SYMMETRIES, bit_indices, canonical, components,
    source_closure, verify,
)

ROOT = Path(__file__).resolve().parent
KEYS = [(b + 16*u + v,b,u,v) for b,pairs in [(0,DEMANDS),(256,EDGES)]
        for i,j in pairs for u,v in [(i,j),(j,i)]]
SOURCES = sum(1 << k for k,b,u,v in KEYS if b == 0)
STARS = [sum(1 << k for k,b,u,v in KEYS if b and t in (u,v)) for t in range(16)]
BUNDLES = [sum(1 << k for k,b,u,v in KEYS if not b and {i,j} == {u,v})
           for i,j in DEMANDS]

@lru_cache(None)
def raw(z):
    q = 0
    for i in bit_indices(z):
        q |= (STARS + BUNDLES)[i]
    return q

def incoming(side):
    return [k for k,b,u,v in KEYS if
            (not b and side >> u & 1) or
            (b and side >> v & 1 and not side >> u & 1)]

@lru_cache(None)
def cut(side):
    def select(base, count):
        return sum(1 << k for k,b,u,v in KEYS if b == base and
                   ((side >> u & 1) + (side >> v & 1)) == count)
    return [side,select(0,1),select(256,1),select(0,2),select(256,2)]

def path(z,y):
    now,goal = raw(z),raw(y)
    assert now | goal == goal
    observed = z & 65535
    candidates = [1 << v for v in bit_indices(observed & 63)]
    candidates += list(components(observed))
    candidates.append(65535)
    result = []
    while goal & ~now:
        old = now
        for u in candidates:
            _,cm,ce,im,ie = cut(u)
            if ce & ~now:
                continue
            nxt = now | cm | (0 if im & ~now else ie)
            if nxt != now:
                result.append(u)
                now = nxt
        assert now != old, (z,y)
    return result

def image(x,p):
    return sum(1 << (b+16*p[u]+p[v]) for k,b,u,v in KEYS if x >> k & 1)

def movement(x,y):
    return next(i for i,p in enumerate(SYMMETRIES) if image(x,p)==y)

def expand(data):
    rows,h,units = [],Counter(),Counter()
    paths,moves = {},{}
    def add(w,kind,*args):
        if w:
            rows.append((abs(w),kind,*args))
    def bal(w,z,js,kind):
        add(w,2,int(w<0),raw(z),sum(1<<j for j in js),kind,*js)
        h[z] += w
        for j in js:
            units[j] -= w
    def mono(w,x,y):
        add(w,1,raw(x),raw(y))
        h[y] += w
        h[x] -= w
    def transfer(w,z,y):
        if raw(z) == raw(y):
            return
        indices = [paths.setdefault(i,len(paths)) for i in path(z,y)]
        add(w,3,int(w<0),raw(z),raw(y),*indices)
    def move(w,x,y,unit=False):
        if x == y:
            return
        i = movement(1<<x if unit else x,1<<y if unit else y)
        add(w,4,int(w<0),int(unit),x,y,moves.setdefault(i,len(moves)))
    for row in data['rows']:
        tag,z,*rest = row['label']
        w = Fraction(row['weight'])
        if tag == 'shannon':
            i,j = (1<<t for t in rest)
            add(w,0,raw(i),raw(j),raw(z))
            for t in [z|i,z|j]:
                h[t] += w
            for t in [z,z|i|j]:
                h[t] -= w
        elif tag == 'mono':
            mono(w,z,z|(1<<rest[0]))
        elif tag == 'conditional_IO':
            assert z == 0
            side, = rest
            js = incoming(side)
            add(2*w,5,raw(side),sum(1<<j for j in js),side,*js)
            h[side] -= 2*w
            h[0] += 2*w
            for j in js:
                units[j] += 2*w
        else:
            assert tag == 'component_CI_le' and z == 1824960
            a,b = 1<<18,1<<21
            add(w,6,817,raw(z),raw(a),raw(b),SOURCES)
            h[z|a] -= w
            h[z|b] -= w
            h[z] += w
            bal(-w,63<<16,list(bit_indices(SOURCES)),0)
            h[63<<16] += w
    for row in data['bound_rows']:
        z = data['entropy_variable_representatives'][row['variable']]
        w = Fraction(row['weight'])
        if row['side'] == 'lower':
            src = next(i<<16 for i in range(64) if canonical(i<<16)==z)
            assert src.bit_count() == row['bound']
            bal(w,src,list(bit_indices(raw(src))),0)
        elif row['bound']==0:
            assert z == 0
            bal(-w,0,[],0)
        else:
            assert row['bound']==6
            full = (63<<16) | z
            mono(w,z,full)
            transfer(w,63<<16,full)
            h[full] -= w
            h[63<<16] += w
            bal(-w,63<<16,list(bit_indices(SOURCES)),0)
    w = Fraction(data['equality']['weight'])
    for v in range(16):
        bal(w,1<<v,incoming(1<<v),1+v)
    # Restore each observed tuple by cuts, then transport by a symmetry.
    closed = Counter()
    for z,w in sorted(h.items()):
        if w:
            y = source_closure(z)
            transfer(-w,z,y)
            closed[y] += w
    residual = Counter()
    for y,w in sorted(closed.items()):
        if w:
            t = canonical(y)
            move(-w,raw(y),raw(t))
            residual[t] += w
    assert not any(residual.values()),[(i,v) for i,v in residual.items() if v][:10]
    for k,b,u,v in KEYS:
        units[k] -= 1 if b else -4
    reduced = Counter()
    for k,w in sorted(units.items()):
        if w:
            j=min(image(1<<k,p).bit_length()-1 for p in SYMMETRIES)
            move(-w,k,j,True)
            reduced[j] += w
    assert not any(reduced.values()),reduced
    scale=lcm(*(r[0].denominator for r in rows))
    return scale,[cut(u) for u in paths],[SYMMETRIES[i][:16] for i in moves],rows

def main():
    data=json.loads((ROOT/'pair22_cost24_exact_certificate.json').read_text())
    verify(data)
    scale,cuts,perms,rows=expand(data)
    def line(values):
        return ' '.join(map(str,values))+'\n'
    with Path(sys.argv[1]).open('w') as f:
        f.write(line([scale,len(cuts),len(perms)]))
        for row in cuts+perms:
            f.write(line(row))
        for w,tag,*args in rows:
            f.write(line([tag,int(w*scale),*args]))
    print(f'{len(cuts)} cuts, {len(perms)} permutations, {len(rows)} instructions')
    print(Counter(r[1] for r in rows))

if __name__=='__main__':
    main()

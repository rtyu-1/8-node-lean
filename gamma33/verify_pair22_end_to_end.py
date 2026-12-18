#!/usr/bin/env python3
"""Portable exact verification of the Gamma(3,3) cost-24 proof.

Usage from the repository root: python3 gamma33/verify_pair22_end_to_end.py [proof.json]
Dependencies: Python standard library only. Input: the exact proof JSON only.

Mathematical model checked here:
  * Gamma has terminals a0..a2=0..2 and b0..b2=3..5, relay o=6,
    and x_ij=7+3*i+j adjacent to a_i,b_j,o.
  * Primitive observations 0..15 are full incident communication records.
    Primitives 16..21 are the six unordered within-triangle message pairs.
    Each pair consists of two independent opposite-direction half-messages;
    each half has entropy 1/2. Total independent source entropy is 6.
  * Records are deterministic functions of all sources. Cut-Crypto and
    deterministic protocol replay justify the observation closure below.
  * The 72 graph automorphisms are imposed by independent-copy symmetrization.
  * Conditional independence across components after observing their boundary
    records is the standard deterministic interactive rectangle property.
  * The normalization C = sum_v H(star_v)-6 is the compression WLOG lemma,
    applied in the closure of normalized entropy vectors, not an identity
    asserted for every uncompressed protocol.

The program checks that every supported inequality is an instance of the
stated rules, all bounds and the normalization have their correct form, and
their exact nonnegative rational combination yields C >= 24. It does not
invoke a floating solver, external binaries, or a precomputed closure table.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import permutations
from pathlib import Path
import json
import sys

if not __debug__:
    raise SystemExit("This verifier requires assertions. Run Python without -O, -OO or PYTHONOPTIMIZE.")

N_VERTEX=16
N_OBSERVATION=22
VERTEX_ALL=(1<<N_VERTEX)-1
SOURCE_ALL=(1<<6)-1
OBSERVATION_ALL=(1<<N_OBSERVATION)-1

# Build the graph directly from its definition.
EDGES=[(v,7+3*i+j) for i in range(3) for j in range(3)
       for v in (i,3+j,6)]
DEMANDS=[(offset+i,offset+j) for offset in (0,3)
         for i in range(3) for j in range(i+1,3)]
ADJ=[0]*N_VERTEX
for u,v in EDGES:
    ADJ[u]|=1<<v
    ADJ[v]|=1<<u
INCIDENT_SOURCE=[0]*N_VERTEX
for k,(u,v) in enumerate(DEMANDS):
    INCIDENT_SOURCE[u]|=1<<k
    INCIDENT_SOURCE[v]|=1<<k

def bit_indices(mask):
    while mask:
        bit=mask&-mask
        yield bit.bit_length()-1
        mask-=bit

@lru_cache(maxsize=None)
def components(observed_vertices):
    """Components of the actual graph with observed vertices removed."""
    remaining=VERTEX_ALL&~observed_vertices
    answer=[]
    while remaining:
        frontier=remaining&-remaining
        component=0
        while frontier:
            component|=frontier
            remaining&=~frontier
            neighbors=0
            for v in bit_indices(frontier):neighbors|=ADJ[v]
            frontier=neighbors&remaining
        answer.append(component)
    return tuple(answer)

@lru_cache(maxsize=None)
def source_closure(mask):
    """Apply only cut recovery and deterministic component replay.

    Observed stars contain the boundary records of every remaining component.
    A pair crossing components (or touching an observed node) is therefore
    recoverable. A component whose every initial half-message is known can
    be replayed from its boundary records, so all its stars are recoverable.
    Iterate these sound operations to a fixed point.
    """
    assert isinstance(mask,int) and 0<=mask<=OBSERVATION_ALL
    observed=mask&VERTEX_ALL
    known=mask>>N_VERTEX
    while True:
        previous=(observed,known)
        parts=components(observed)
        owner={v:i for i,part in enumerate(parts) for v in bit_indices(part)}
        for k,(u,v) in enumerate(DEMANDS):
            if u not in owner or v not in owner or owner[u]!=owner[v]:known|=1<<k
        for part in parts:
            required=0
            for v in bit_indices(part):required|=INCIDENT_SOURCE[v]
            if required&~known==0:observed|=part
        if previous==(observed,known):return observed|(known<<N_VERTEX)

def build_symmetries():
    """Construct and validate all 3! * 3! * 2 graph automorphisms."""
    result=[]
    demand_index={tuple(sorted(pair)):k for k,pair in enumerate(DEMANDS)}
    edge_set={tuple(sorted(e)) for e in EDGES}
    for pa in permutations(range(3)):
        for pb in permutations(range(3)):
            for swap in (False,True):
                p=[0]*N_OBSERVATION
                for i in range(3):
                    p[i]=(3 if swap else 0)+pa[i]
                    p[3+i]=(0 if swap else 3)+pb[i]
                p[6]=6
                for i in range(3):
                    for j in range(3):
                        p[7+3*i+j]=7+(3*pb[j]+pa[i] if swap else 3*pa[i]+pb[j])
                for k,(u,v) in enumerate(DEMANDS):
                    p[16+k]=16+demand_index[tuple(sorted((p[u],p[v]))) ]
                assert sorted(p)==list(range(N_OBSERVATION))
                assert {tuple(sorted((p[u],p[v]))) for u,v in EDGES}==edge_set
                result.append(tuple(p))
    assert len(result)==len(set(result))==72
    return tuple(result)

SYMMETRIES=build_symmetries()

@lru_cache(maxsize=None)
def canonical(mask):
    closed=source_closure(mask)
    positions=tuple(bit_indices(closed))
    return min(sum(1<<p[i] for i in positions) for p in SYMMETRIES)

def verify(certificate):
    reps=certificate['entropy_variable_representatives']
    assert reps==sorted(set(reps))
    q=len(reps)
    assert q==2196 and certificate['shape'][1]==q+4
    lookup={mask:j for j,mask in enumerate(reps)}
    for mask in reps:
        assert canonical(mask)==mask,('noncanonical representative',mask)

    def h(mask):
        rep=canonical(mask)
        assert rep in lookup,('missing representative',mask,rep)
        return lookup[rep]

    def entropy_expression(terms):
        expression=Counter()
        for mask,coefficient in terms:expression[h(mask)]+=coefficient
        return {j:a for j,a in expression.items() if a}

    def negate(expression):return {j:-a for j,a in expression.items()}

    def derive_row(label):
        kind=label[0]
        if kind=='shannon':
            _,s,i,j=label
            assert 0<=j<i<N_OBSERVATION
            expression=entropy_expression([(s|(1<<i),1),(s|(1<<j),1),
                                           (s,-1),(s|(1<<i)|(1<<j),-1)])
            return negate(expression),0
        if kind=='mono':
            _,s,i=label
            assert 0<=i<N_OBSERVATION
            return negate(entropy_expression([(s|(1<<i),1),(s,-1)])),0
        if kind in ('component_CI_le','component_CI_ge'):
            _,obs=label
            pieces=[]
            for part in components(obs&VERTEX_ALL):
                internal=sum(1<<k for k,(u,v) in enumerate(DEMANDS)
                             if part&(1<<u) and part&(1<<v))
                if internal:pieces.append(internal<<N_VERTEX)
            # Posterior independence gives sum H(Z,M_component)
            # +(1-number_of_components)H(Z) = H(all sources,Z) = 6.
            expression=entropy_expression([(obs|piece,1) for piece in pieces]
                                           +[(obs,1-len(pieces))])
            return (expression,6) if kind.endswith('_le') else (negate(expression),-6)
        if kind=='conditional_IO':
            _,obs,nodes=label
            # Every IO row in this proof is unconditional. Deliberately
            # reject external-genie variants instead of assuming their validity.
            assert obs==0 and 0<=nodes<=VERTEX_ALL
            counts=[0]*4
            for u,v in EDGES:
                orbit=2 if u==6 else 0
                if nodes&(1<<v) and not nodes&(1<<u):counts[orbit]+=1
                if nodes&(1<<u) and not nodes&(1<<v):counts[orbit+1]+=1
            # Each terminal initially owns two independent half-messages.
            source_half_count=sum(INCIDENT_SOURCE[v].bit_count()
                                  for v in bit_indices(nodes))
            expression=entropy_expression([(nodes,2),(0,-2)])
            for k,n in enumerate(counts):
                if n:expression[q+k]=-2*n
            return expression,source_half_count
        raise AssertionError(('unsupported row type',kind))

    # The four directional rates have no upper bound. The entropy
    # coordinates are bounded by the total source entropy, six.
    actual_bounds={j:(0,6) for j in range(q)}
    for source_subset in range(64):
        j=h(source_subset<<N_VERTEX)
        n=source_subset.bit_count()
        if actual_bounds[j]!=(0,6):assert actual_bounds[j]==(n,n)
        actual_bounds[j]=(n,n)
    assert actual_bounds[h(OBSERVATION_ALL)]==(6,6)
    actual_bounds.update({q+k:(0,None) for k in range(4)})

    coeff=Counter()
    right=Fraction()
    histogram=Counter()
    for row in certificate['rows']:
        expression,rhs=derive_row(row['label'])
        assert len({j for j,_ in row['terms']})==len(row['terms'])
        provided={j:a for j,a in row['terms'] if a}
        assert expression==provided,('row mismatch',row['original_row'],row['label'])
        assert rhs==row['rhs']
        w=Fraction(row['weight'])
        assert w>=0
        for j,a in expression.items():coeff[j]+=w*a
        right+=w*rhs
        histogram[row['label'][0]]+=1

    for row in certificate['bound_rows']:
        j=row['variable']
        assert j in actual_bounds
        side=row['side']
        assert side in ('lower','upper')
        bound=actual_bounds[j][0 if side=='lower' else 1]
        assert bound is not None and bound==row['bound'],('invalid variable bound',row)
        w=Fraction(row['weight'])
        assert w>=0
        sign=-1 if side=='lower' else 1
        coeff[j]+=sign*w
        right+=sign*w*bound

    # Check the precise compression normalization, including its sign.
    equality=Counter({q:18,q+1:18,q+2:9,q+3:9})
    for v in range(N_VERTEX):equality[h(1<<v)]-=1
    equality={j:a for j,a in equality.items() if a}
    eqrow=certificate['equality']
    assert len(dict(eqrow['terms'])) == len(eqrow['terms']), 'duplicate normalization coordinate'
    assert dict(eqrow['terms'])==equality and eqrow['rhs']==-6
    w=Fraction(eqrow['weight'])  # Equality multipliers may have either sign.
    for j,a in equality.items():coeff[j]+=w*a
    right-=6*w

    expected_target={q:-18,q+1:-18,q+2:-9,q+3:-9}
    assert len(dict(certificate['target_terms'])) == len(certificate['target_terms']), 'duplicate target coordinate'
    assert dict(certificate['target_terms'])==expected_target
    assert all(coeff[j]==expected_target.get(j,0) for j in range(q+4))
    assert all(0<=j<q+4 for j in coeff)
    assert right==certificate['target_rhs']==-24
    assert dict(histogram)==certificate['support_histogram']
    print('PASS: independently rebuilt graph, 72 symmetries, source closure,')
    print('      every supported inequality, all bounds, normalization, and')
    print('      every one of the 2200 exact rational coefficient identities.')
    print('Supported row types:',dict(histogram))
    print('CERTIFIED: 18*b0 + 18*b1 + 9*b2 + 9*b3 >= 24.')
    print('Appendix D: 18(a+b) + 9(c+d) >= 24, where (a,b,c,d) = (b0,b1,b2,b3).')

if __name__=='__main__':
    if len(sys.argv) > 2:
        raise SystemExit("Usage: python3 gamma33/verify_pair22_end_to_end.py [proof.json]")
    filename=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('pair22_cost24_exact_certificate.json')
    verify(json.loads(filename.read_text(encoding='utf-8')))

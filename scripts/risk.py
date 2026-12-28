"""Independent checks of the local hypotheses in sections IV-V. No external packages."""
from itertools import combinations, product
from math import comb as C

def verify_frames(paths, swap=False):
    # Directly enumerate ALL pairs on a labelled universe. Six frame points
    # and eight extra points suffice even if both marks avoid the frame.
    # Construct a possible completion by joining oriented path components.
    k = sum(map(len,paths))
    points = range(k+8)
    marks = list(combinations(points,4))
    allmarks = (1 << len(marks))-1
    masks = {e:0 for e in combinations(points,2)}
    for i,M in enumerate(marks):
        for e in combinations(M,2):
            masks[e] |= 1 << i
    cover = [0]*len(marks)
    def extend(rows):
        pairs = {tuple(sorted((u,v))) for row in rows for u,v in zip(row,row[1:])}
        base = 0
        for e in pairs:
            base |= masks[e]
        # end -> current component. Non-endpoints cannot accept an edge.
        ends = {v:i for i,row in enumerate(rows) for v in (row[0],row[-1])}
        for v in range(k,k+8):
            ends[v] = v
        def candidates(ep):
            return [e for e in combinations(points,2)
                    if e[0] in ep and e[1] in ep and ep[e[0]] != ep[e[1]]]
        options = {}
        for u,v in candidates(ends):
            remaining = dict(ends)
            for x in (u,v):
                if x<k:
                    del remaining[x]
            for x in remaining:
                if remaining[x]==ends[v]:
                    remaining[x]=ends[u]
            mask = base | masks[u,v]
            for e in candidates(remaining):
                mask |= masks[e]
            options[u,v]=mask
        one = base
        for e in options: one |= masks[e]
        assert one == allmarks
        for i,M in enumerate(marks):
            if (base>>i)&1:
                cover[i] = allmarks
            else:
                for e in combinations(M,2):
                    cover[i] |= options.get(e,0)
    extend(paths)
    def missing():
        for i,row in enumerate(cover):
            if row!=allmarks:
                j=(allmarks^row).bit_length()-1
                return marks[i],marks[j]
    if swap:
        print('Fixed P6 negative control:',missing())
        assert missing() is not None
        extend([(5,1,2,3,4,0)])
    assert missing() is None, (paths,missing())
    print('Frames',paths,'swap',swap,'ordered pairs incl. repeats',len(marks)**2,'OK')
    return len(marks)**2

def blocking():
    # Every four-set with the specified incidence must contain a forbidden
    # adjacency. Include four unrestricted fresh vertices in every test.
    def test(path,guard):
        edges=[{i,j} for row in path for i,j in zip(row,row[1:])]
        for A in map(set,combinations(range(10),4)):
            assert not guard(A) or any(E<=A for E in edges), (path,A)
    test([(1,0,2),(3,4)],lambda A:0 in A and A&{1,2,3} and A&{1,2,4})
    test([(1,0,2),(4,3,5)],lambda A:0 in A and A&{1,2,3} and A&{1,4,5})
    # x,r,y,s = 1,2,3,4. 0 and 5 are the other points of the witness.
    for a,b in [(0,5),(5,0)]:
        test([(a,1,2,3,4,b)],lambda A:A&{1,3} and A&{2,4} and A&{0,2,3,5})
    test([(2,1,4,3)],lambda A:A&{1,3} and A&{2,4} and A&{1,2,3,4}!={2,3})
    test([(0,1,2,3,4)],lambda A:len(A&{1,2,3})>=2 and (2 in A or A&{0,4}))
    # Single-edge branch and star branch, including sharing exactly one endpoint.
    for B in [(3,4),(4,5)]:
        test([(2,0,3,1,4)] if 3 in B else [(2,0,3),(4,1,5)],
             lambda A:(0 in A and 1 not in A and A&{2,3}) or
                      (1 in A and 0 not in A and A&set(B)))
        test([(2,0,3,4)] if 3 in B else [(2,0,3),(4,5)],
             lambda A:(0 in A and A&{2,3}) or set(B)<=A)
    print('Blocking implications: both P6 orientations, transversal pairs, single edge, triangle and star OK')

def shadow(n,k,r):
    # Generate colex by numeric bit masks; record actual unions, no binomial recursion.
    masks=sorted(sum(1<<i for i in A) for A in combinations(range(n),k))
    union=set()
    sizes=[0]
    for M in masks:
        union.update(combinations([i for i in range(n) if M>>i&1],r))
        sizes.append(len(union))
    return sizes

def template(n):
    # Normalize the first off-center pair up to permutation. Visit every possible
    # third witness on the remaining ground set, including degenerate overlap.
    U=set(range(n-1))
    T=3*C(n-3,2)+3
    assert T==3*C(n-3,2)+n-3-(n-5)+1
    triples=list(map(set, combinations(U,3)))
    off=list(map(set,combinations(U,4)))
    A={0,1,2,3}
    bounds=[]
    for r in [1,2,3]:
        B=set(range(4-r,8-r))
        common=A&B
        live=[s for s in triples if s&A and s&B]
        if r<3:
            bounds.append(len(live)+2)
        for D in off:
            if D in [A,B] or not A&D or not B&D: continue
            if r<3:
                bounds.append(sum(bool(s&D) for s in live)+n-4)
            elif len(A&D)==len(B&D)==3 and not common<=D:
                poss=[E for E in off if all(len(E&X)>=3 for X in (A,B,D))]
                assert all(E<=A|B for E in poss)
                bounds.append(sum(bool(s&D) for s in live)+len(poss))
    assert max(bounds)<T
    # Check all common-triple sizes, including 4 or more off-center members.
    for mu in range(2,n-3):
        R={0,1,2}
        B=set(range(3,3+mu))
        hits=[s for s in triples if all(s&(R|{b}) for b in B)]
        assert all(s&R or (mu<=3 and B<=s) for s in hits)
    # High diversity: use the true size p+c in the average degree test.
    a=n-5
    total=shadow(n-1,a,3)
    Q=shadow(n-2,a,3)
    L=shadow(n-2,a-1,2)
    Z=shadow(n-3,a-1,2)
    Y=shadow(n-3,a,3)
    surv=set()
    gap1=gap2=gap3=10**6
    count=0
    for q,l in product(range(len(Q)),range(len(L))):
        if q+l<n-3: continue
        cl=C(n-2,2)-L[l]
        ph=C(n-2,3)-Q[q]
        lo=max(T-q-l,(4*T+n-1)//n)
        hi=min(C(n-1,3)-total[q+l],4*cl,cl*(n-1)//3)
        if ph<q or hi<lo or ph+cl<lo: continue
        surv.add((q,l))
        for h in range(lo,hi+1):
            # Least feasible p gives weakest exclusion and largest c.
            p=max(q,h-cl)
            if n*h<4*(h+q+l) or h-p<max((h+3)//4,(3*h+n-2)//(n-1)): continue
            count+=1
            for d in range((p+2)//3,min(C(n-3,2),ph-1)+1):
                if max(p,d+1)>3*d: continue
                bound=C(n-3,2)-Z[max(1,p-d)]+C(n-3,3)-Y[d]
                gap1=min(gap1,q-bound)
            gap2=min(gap2,p-(C(n-3,2)-C(n-7,2)))
            if l: gap3=min(gap3,q+l-(h-p))
    assert count and min(gap1,gap2,gap3)>0
    print('n',n,'small exceptional upper',max(bounds),'threshold',T,'(q,l)',len(surv),
          'viable (q,l,h)',count,'margins',gap1,gap2,gap3 if gap3<10**6 else 'no l>0')

def sharp(m):
    # Core 0, leaves 1,2,3. One of the two exceptional sets disappears.
    R={1,2,3}
    family=[set(A) for A in combinations(range(m+1),4) if 0 in A and R.intersection(A)]
    family.extend([R|{4},R|{m}])
    kept=[A for A in family if m not in A]
    assert all(A&B for A,B in combinations(family,2))
    def mu(F,n):
        return min(sum(i not in A for A in F) for i in range(n))
    assert mu(family,m+1)==2 and mu(kept,m)==1
    assert len(kept)==3*C(m-3,2)+m-3-(m-5)
    print('Sharp equality:',m,len(kept),'mu 2 -> 1')

def layers(m):
    # By symmetry, fix each complete template and move the one/two heavy points.
    from itertools import combinations_with_replacement
    U=set(range(m))
    R={1,2,3}
    all4=list(map(set,combinations(U,4)))
    cap=lambda v:3*C(v-3,2)+v-3
    cases=0
    for kind in range(4):
        edges=list(map(set,combinations(R,2))) if not kind else [{0,r} for r in R]
        base=[A for A in all4 if any(e<=A for e in edges)]
        if kind==0:extra=[]
        elif kind==1:extra=[A for A in all4 if R<=A and 0 not in A]
        else:
            B=set(range(4,4+kind))
            extra=[R|{b} for b in B]+[A for A in all4 if 0 in A and not A&R and B<=A]
        family=base+extra
        assert len(extra)<=m-4 and len(family)<=cap(m)
        assert all(A&B for A,B in combinations(family,2))
        assert min(sum(i not in A for A in family) for i in U)>=2
        for s in (1,2):
            v=m-s
            p=C(v-2,2)
            bounds=[m-4,p+m-4,2*p-(v-3)+m-4,cap(v)]
            for marked in map(set,combinations(U,s)):
                r=sum(not e&marked for e in edges)
                ordinary=sum(not A&marked for A in family)
                assert ordinary<=min(bounds[r],cap(v))
                if r==0 and all(not e<=marked for e in edges):
                    assert len(set.union(*edges)-marked)==3
                cases+=1
    # Independent final frequency screen and all realizable per-template
    # endpoint counts (a,b,c,ordinary,distinct ordinary leaves away from xy).
    X,Y=0,1
    types=set()
    for vertices in combinations(range(6),3):
        for center in [None]+[i for i in range(6) if i not in vertices]:
            E=list(map(set,combinations(vertices,2))) if center is None else [{center,i} for i in vertices]
            mixed=[e for e in E if len(e&{X,Y})==1]
            c=int({X,Y} in E)
            types.add((sum(X in e for e in mixed),sum(Y in e for e in mixed),
                c,3-c-len(mixed),0 if c else len(set().union(*mixed)-{X,Y})))
    survivors=trials=0
    for v in (m-2,m-1):
        p=C(v-2,2)
        b=[m-4,p+m-4,2*p-(v-3)+m-4,cap(v)]
        E=(m-5)*cap(m)+29-m-C(m,4)-2*C(m-1,3)
        assert p>E
        for d in range(1+E//(m-5)):
            for row in combinations_with_replacement(range(4),m-5-d):
                cost=sum(min(v-3,r*sum(row[:i])) for i,r in enumerate(row))
                J=E-d*(m-5)-cost
                if J<0 or sum(b[r] for r in row)+d*cap(v)-cost+29-m<C(v,4):continue
                survivors+=1
                assert v==m-2 and J<=5 and 3*len(row)-sum(row)>=14
                opts=[list(combinations_with_replacement([T for T in types if T[3]==r],row.count(r))) for r in range(4)]
                for grouped in product(*opts):
                    tt=sum(grouped,())
                    a,y,c,_,leaf=zip(*tt)
                    if sum(a)>6 or sum(y)>6:continue
                    trials+=1
                    # Minimize the overlap on the double layer after splitting
                    # repeated leaves. Select at most v leaves, largest groups first.
                    assert sum(c)>=2
                    if sum(c)>3:loss=C(v,2)
                    elif sum(c)==3:
                        assert sum(leaf)>0
                        loss=v-1
                    else:
                        k=loss=0
                        for t in sorted(leaf,reverse=True):
                            h=min(t,v-k)
                            loss+=k*h
                            k+=h
                    assert loss>J,(m,tt,loss,J)
    print('Layer check:',m,'marked templates',cases,'frequency survivors',survivors,
          'xy endpoint patterns after a,b<=6',trials)
    return survivors

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    print('Total labelled pairs:',sum(verify_frames(p,swap) for p,swap in [
        ([(0,1,2,3,4)],False), ([(0,1,2,3,4,5)],True), ([(0,1,2),(3,4)],False),
        ([(0,1,2),(3,4,5)],False)]))
    blocking()
    for n in range(12,16):
        template(n)
        sharp(n)
    assert sum(layers(m) for m in range(12,16))==36

"""Independent signed-circuit and arithmetic checks. Standard Python 3.10+."""
from itertools import combinations
from math import comb
from functools import lru_cache

def need(ok, detail):
    if not ok:
        raise ArithmeticError(detail)

def C(a,b):
    return comb(a,b) if 0<=b<=a else 0

@lru_cache(None)
def base(n,r):
    return 2*sum(C(n-1,i) for i in range(r-4))

@lru_cache(None)
def F(n,r):
    if n==r:
        return 1<<n
    if r<5:
        return 0
    d=n-r
    return base(n,r)+2*(C(r-d-2,d+1)+2*C(r-d-3,d)
        +C(r-3,d+3)+C(r-4,d+2)+n*C(r-3,d+1))

def half_slack(n,r):
    d=n-r
    a=r-d-2
    return (2*C(a,d-1)+C(a-1,d-2)+2*C(a-2,d-2)
        +(n-1)*C(r-4,d-1)-C(r-5,d-1))

def signed(n,r):
    # Bit R in a Python integer stands for a whole reorientation subset.
    full=(1<<(1<<n))-1
    reversed_at=[(full//((1<<(1<<i))+1))<<(1<<i) for i in range(n)]
    passes=full
    rejected_pairs=0
    for support in combinations(range(n),r+1):
        # After reorientation, keep track of <3 positives and <3 negatives
        # over all subsets simultaneously. Both signs on each support are
        # covered by testing the two counts of just one signed circuit.
        p0=m0=full
        p1=p2=m1=m2=0
        for j,e in enumerate(support):
            plus=reversed_at[e] if j%2 else full^reversed_at[e]
            minus=full^plus
            p0,p1,p2=p0&minus,(p1&minus)|(p0&plus),(p2&minus)|(p1&plus)
            m0,m1,m2=m0&plus,(m1&plus)|(m0&minus),(m2&plus)|(m1&minus)
        bad=p0|p1|p2|m0|m1|m2
        passes &= full^bad
        rejected_pairs+=bad.bit_count()
    return passes,rejected_pairs

def main():
    length_tests=0
    tab={(6,8):32,(7,9):152,(7,10):112,(8,10):484,(8,11):462,(8,12):488}
    for n in range(2,16):
        for r in range(1,n):
            v,total=signed(n,r)
            need(v.bit_count()==F(n,r),(n,r,"count"))
            if (r,n) in tab:
                need(v.bit_count()==tab[r,n],"figure 6")
            if (r,n)==(11,15):
                need(total==575120 and v.bit_count()==14668,"example")
                print("Rank 11, n=15, exact count",v.bit_count(),"base",base(n,r),
                      "excess",v.bit_count()-base(n,r),"rejecting incidences",total)
            length_tests+=1
    print("Direct signed-circuit checks 1 <= r < n <= 15",length_tests,"including all six table cases")
    for N in (80,200,300):
        eq=st=gap=0
        for n in range(6,N+1):
            for r in range(5,n):
                v=F(n,r)
                if n==r+1:
                    need(v==2**n-2*(1+n+comb(n,2)),"single support")
                need((v>base(n,r))==(n<=2*r-4),"excess")
                need(v>=base(n,r),"lower bound")
                gap+=int(n<=2*r-4)
                diff=F(n-1,r)+F(n-1,r-1)-v
                need(diff==2*half_slack(n,r),(n,r,"difference"))
                need(diff>=0 and (diff==0)==(n>=2*r-2),"recurrence")
                st+=int(diff>0)
                eq+=int(diff==0)
        print("Full triangle to n =",N,"pairs",eq+st,"positive excess",gap,"strict recurrence",st,"equality",eq)
    print("PASS")

if __name__=="__main__":
    main()

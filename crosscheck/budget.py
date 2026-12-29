"""Count executions of the important branches and test them on added cases."""
from collections import Counter
from bisect import bisect_right
from itertools import chain
def allocations(us,windows):
    U=sum(us)
    L=max(us)
    S=[sum(min(u,i) for u in us) for i in range(L+1)]
    visits=Counter()
    for R in windows:
        bs=range(R//4+1) if R<200 else {0,1,4,16,32,R//4,R//8,R//16,R//64,R//1024}
        for b in bs:
            visits['budgets']+=1
            E=min(L,max(1,((R-1)//(b+1)).bit_length()))
            # Compare integer E with the original threshold definition.
            assert (E==1 or (b+1)*(1<<(E-1))<R) and (E==L or R<=(b+1)*(1<<E))
            T=1
            target=min(U*(b+1),S[E]*(b+1)+U)
            while T*(b+1)<target: T*=2
            f=bisect_right(S,T)-1
            used=0
            for u in us:
                k=min(u,4*min(u,f)+4*u*T//U)
                used+=k
                if k==u:
                    visits['terminal']+=1
                else:
                    visits['proper']+=1
                    assert E<L and k>=E+3 and 4*u<=k*(b+1)
                    assert 8*R <= (b+1)*(1<<k)
                    assert 2*R*k+(1<<k)*u < (b+1)*k*(1<<k)
                    if R>1<<(2*u): visits['long proper']+=1
            assert used<=8*T
    return visits

original=((1,), (1,2,3,5), (4,4,4), (1,3,12,27))
baseline=sum((allocations(us,range(1,161)) for us in original),Counter())
print('first four profiles',baseline)
assert baseline['budgets']==13280 and not baseline['proper']
added=((64,), (1,3,12,27,96), (1,3,8,32,64,128,256), (67,75,90,132,299))
extra=sum((allocations(us,chain(range(1,161),(2**j+i for j in range(8,700,7)
                                           for i in (-1,0,1)))) for us in added),Counter())
print('extended suite including the single-class cases below',extra)
assert (extra['proper'],extra['long proper']) == (21029,7950)
print('single class, u=64, R up to 160',allocations((64,),range(1,161)))

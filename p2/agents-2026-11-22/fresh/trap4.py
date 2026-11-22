import sys
from trap2 import trap, stp
from collections import defaultdict
m=int(sys.argv[1])
start,S=trap(m,4096)
ev=[R for p,R in S if p==0]
succ={}
for R in ev:
    s=set()
    for a in (0,1):
        R1=stp(R,0,a,m)
        for b in (0,1): s.add(stp(R1,1,b,m))
    succ[R]=s
def adv(A,bit): return frozenset(x for R in A if (R&1)==bit for x in succ[R])
# recurrent part: iterate determinized automaton from full set, collect all subset states, then build DFA
init=frozenset(ev)
states={init:0}; trans={}; fr=[init]
while fr:
    nf=[]
    for A in fr:
        for bit in (0,1):
            B=adv(A,bit)
            if B:
                if B not in states: states[B]=len(states); nf.append(B)
                trans[(states[A],bit)]=states[B]
    fr=nf
n=len(states); print('determinized states',n)
# minimise (all states accepting; partial DFA; add sink)
sink=n
def t(s,b): return trans.get((s,b),sink) if s!=sink else sink
part=[0]*n+[1]
while True:
    sig={}
    newp=[]
    for s in range(n+1):
        k=(part[s],part[t(s,0)],part[t(s,1)])
        if k not in sig: sig[k]=len(sig)
        newp.append(sig[k])
    if newp==part: break
    part=newp
k=len(set(part)); print('minimal DFA states (incl sink):',k)
# print minimal DFA
rep={}
for s in range(n+1): rep.setdefault(part[s],s)
for c in sorted(rep):
    s=rep[c]
    if s==sink: print(c,'SINK'); continue
    print(c,'0->',part[t(s,0)],'1->',part[t(s,1)], '(init)' if part[0]==c else '')
print('sink class',part[sink])
# strongly connected recurrent core
import pickle; pickle.dump((part,trans,n),open('dfa%d.pkl'%m,'wb'))

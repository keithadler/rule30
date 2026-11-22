# Compare the e-language of the m=18 trap (minimal DFA saved by trap4.py) with factors of B^omega,
# B = {5, 3555, 353555, 35353555} written as gaps between ones of e.
import pickle, itertools
part,trans,n=pickle.load(open('dfa18.pkl','rb'))
sink=n
def t(s,b): return trans.get((s,b),sink) if s!=sink else sink
N=44
# all e-words of length N accepted from ANY determinized state reachable after >= 60 steps (recurrent part)
cur={0}
for i in range(60): cur={t(s,b) for s in cur for b in (0,1)}-{sink}
words=set()
def rec(s,w):
    if len(w)==N: words.add(w); return
    for b in (0,1):
        u=t(s,b)
        if u!=sink: rec(u,w+str(b))
for s in cur: rec(s,'')
# factors of B^omega as e-words
B=['5','3555','353555','35353555']
def toe(g): return ''.join('1'+'0'*(int(c)-1) for c in g)
fac=set()
seqs=set()
def build(g):
    if len(toe(g))>=N+2*40: seqs.add(g); return
    for b in B: build(g+b)
import sys; sys.setrecursionlimit(10000)
# enumerate block sequences long enough, collect all length-N factors
def gen(g,L):
    e=toe(g)
    if len(e)>=L:
        for i in range(0,len(e)-N+1): fac.add(e[i:i+N])
        return
    for b in B: gen(g+b,L)
gen('',N+45)
print('DFA words of length',N,':',len(words),' factors of B^omega:',len(fac),' equal:',words==fac, ' DFA-only:',len(words-fac),' B-only:',len(fac-words))

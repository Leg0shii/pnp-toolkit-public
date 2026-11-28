# stripcomments.py <in.lean> <out.lean>: remove all Lean comments (nested /- -/ incl. doc comments, and -- line comments).
# The project's plain-file rules forbid string literals, so no string-awareness is needed (refuses if a double quote is present).
import sys
s=open(sys.argv[1],encoding='utf-8').read()
assert '"' not in s, 'double quote present'
out=[]; i=0; depth=0; n=len(s)
while i<n:
    if s.startswith('/-',i): depth+=1; i+=2; continue
    if depth and s.startswith('-/',i): depth-=1; i+=2; continue
    if depth: i+=1; continue
    if s.startswith('--',i):
        j=s.find('\n',i); i=n if j<0 else j; continue
    out.append(s[i]); i+=1
assert depth==0, 'unbalanced block comment'
lines=[l.rstrip() for l in ''.join(out).split('\n')]
res=[]; 
for l in lines:                       # collapse runs of blank lines left behind
    if l=='' and res and res[-1]=='': continue
    res.append(l)
open(sys.argv[2],'w',encoding='utf-8').write('\n'.join(res).strip('\n')+'\n')

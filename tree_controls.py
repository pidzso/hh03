# Controls for Proposition 7.5: spoiled copies of trees/gamma4.txt must be rejected by tree_verify_rankings and by tree_verify_subsets.
# usage: python tree_controls.py      The two programs are built, and the copies written, in a temporary folder that is removed at the end.
import os,re,shutil,subprocess,tempfile
L=open('trees/gamma4.txt').read().split('\n')
tmp=tempfile.mkdtemp(); exe={}
for d in ('tree_verify_rankings','tree_verify_subsets'):
    exe[d]=os.path.join(tmp,d+'.exe'); subprocess.run(['go','-C',d,'build','-o',exe[d],'.'],check=True)
wrong=0
def run(name,lines,want='REJECTED'):
    global wrong
    f=os.path.join(tmp,'spoiled.txt'); open(f,'w').write('\n'.join(lines)+'\n')
    for d in exe:
        r=subprocess.run([exe[d],'8','4',f],cwd=d,capture_output=True,text=True).stdout.split(' ')[0].strip()
        wrong+=r!=want; print(name,'-',d,'->',r or 'no verdict')
if L[-1]=='': L=L[:-1]
j=[i for i,l in enumerate(L) if l[0]=='J']; c=[i for i,l in enumerate(L) if l[0]=='C']
run('unchanged',L,'ACCEPTED')
run('one root line removed',L[:j[20]]+L[j[20]+1:])
M=L[:]; M[c[100]]=re.sub(r'(\d+):(\d+):(\d+)$',lambda m:f'{m[1]}:{int(m[2])+50}:{m[3]}',M[c[100]]); run('one multiplier +50',M)
M=L[:]; k=next(i for i in c if re.search(r':(3|5|6|9|10|12|18|20|24|68)( |$)',M[i])); M[k]=re.sub(r':(3|5|6|9|10|12|18|20|24|68)( |$)',lambda m:':%d%s'%(int(m[1])&(int(m[1])-1),m[2]),M[k],count=1); run('one possible challenger struck from a list',M)
M=L[:]; i=j[30]; n=M[i]; p=n.rfind(' P '); t=n[p+1:].split(); a=int(t[3]); t2=t[:3]+[str(a-1)]+t[4:]
# last P node of the line: cut its last child (a leaf or X)
q=t2; q=q[:-4]; M[i]=n[:p+1]+' '.join(q); run('last branch of one node removed',M)
M=L[:]; M[j[30]]=re.sub(r' L\S+',' X',M[j[30]],count=1); run('one certificate leaf declared contradictory',M)
shutil.rmtree(tmp)
print('THE UNCHANGED TREE IS ACCEPTED AND EVERY SPOILED ONE REJECTED BY BOTH PROGRAMS' if wrong==0 else 'FAILS: %d wrong verdicts'%wrong)

# python R/hh03/gen/mutate.py <empty folder>, from the project root: writes changed copies of the four files into the folder and
# compiles them one after the other. Every copy must be refused. Prints one line per copy: exit status, number of errors,
# the theorems that no longer hold (their axioms contain sorryAx) and those that still do.
import os,re,subprocess,sys,time
src=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); out=sys.argv[1]
M=[("SmallElections","A","a candidate reflected","(31, 118), (54, 22)","(31, -118), (54, 22)"),
   ("SmallElections","B","a voter position reflected","![(119, 24), (59, 0)","![(119, -24), (59, 0)"),
   ("SmallElections","C","one weight","def W10 : Fin 8 → ℕ := ![1, 1, 1, 2, 1, 2, 0, 2]","def W10 : Fin 8 → ℕ := ![1, 1, 1, 2, 2, 1, 0, 2]"),
   ("SmallElections","D","six voters in place of five","theorem at_most_five_voters [Finite C] (hV0 : 0 < Fintype.card V) (hV : Fintype.card V ≤ 5)",
    "theorem at_most_five_voters [Finite C] (hV0 : 0 < Fintype.card V) (hV : Fintype.card V ≤ 6)"),
   ("Examples","A","one of the six voters reflected","![(3014, 5274)","![(3014, -5274)"),
   ("Examples","B","one of the eight voters reflected","![(158, 194)","![(158, -194)"),
   ("Examples","C","one of the nine voters reflected","(26, 74), (25, 79)","(26, -74), (25, 79)"),
   ("Sharp","A","a voter position reflected","![(-30043, -37988)","![(30043, -37988)"),
   ("Sharp","B","5 k + 1 in place of 5 k","∃ d, 5 * k ≤ capture","∃ d, 5 * k + 1 ≤ capture"),
   ("Pairs","A","a smaller constant","5 / 8","3 / 5"),
   ("Pairs","B","an arm made larger","def Arm4 (c d : ℝ × ℝ) : Prop := c.1 + c.2 ≤ d.1 - d.2 ∧ c.1 - c.2 < d.1 + d.2 ∧ ",
    "def Arm4 (c d : ℝ × ℝ) : Prop := c.1 + c.2 ≤ d.1 - d.2 ∧ ")]
bad=0
for f,k,what,a,b in M:
    s=open(os.path.join(src,f+".lean"),encoding="utf-8").read()
    n=s.count(a); assert n==1 or (f,k)==("Pairs","A") and n>1,(f,k,n)
    p=os.path.join(out,f"{f}_{k}.lean"); open(p,"w",encoding="utf-8",newline="\n").write(s.replace(a,b))
    t=time.time(); r=subprocess.run(["lake","env","lean","-j2",p],capture_output=True,text=True,encoding="utf-8")
    o=r.stdout+r.stderr; ax=re.findall(r"'HH03\.(\S+)' depends on axioms: \[([^\]]*)\]",o)
    e=len(re.findall(r": error",o)); bad+=r.returncode==0
    print(f"{f}_{k} ({what}): exit {r.returncode}, {e} errors, {time.time()-t:.0f} s; broken: {', '.join(x for x,y in ax if 'sorryAx' in y)}; "
          f"unaffected: {', '.join(x for x,y in ax if 'sorryAx' not in y)}",flush=True)
print("copies accepted (must be 0):",bad)

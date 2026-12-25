# python R/hh03/gen/mutate.py <empty folder>, from the project root: writes changed copies of the five files into the folder and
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
    "def Arm4 (c d : ℝ × ℝ) : Prop := c.1 + c.2 ≤ d.1 - d.2 ∧ "),
   ("SmallElections","E","a single candidate in place of a pair","(∃ T : Finset C, T.card ≤ 2 ∧ CondorcetWinning P T) ∧ ∃ k, CondorcetDim P k ∧ k ≤ 2 := by",
    "(∃ T : Finset C, T.card ≤ 1 ∧ CondorcetWinning P T) ∧ ∃ k, CondorcetDim P k ∧ k ≤ 2 := by"),
   ("Sharp","C","k in place of 2 k, maximum distance","d {2, 5} ≤\n          2 * k := by","d {2, 5} ≤\n          k := by"),
   ("Further","A","the farther candidate in place of the nearer one","theorem l1_sym_point {o c d : ℝ × ℝ} (h : l1 o c ≤ l1 o d)",
    "theorem l1_sym_point {o c d : ℝ × ℝ} (h : l1 o d ≤ l1 o c)"),
   ("Further","B","four beaters in place of three","3 ≤ (univ.filter fun d => B d c).card := by","4 ≤ (univ.filter fun d => B d c).card := by"),
   ("Further","C","eight candidates in place of seven","    7 ≤ Fintype.card C := by\n  have hirr","    8 ≤ Fintype.card C := by\n  have hirr"),
   ("Further","D","a cone made larger","theorem cone_east {c d v : ℝ × ℝ} (hd : |d.2 - c.2| ≤ d.1 - c.1)","theorem cone_east {c d v : ℝ × ℝ} (hd : |d.2 - c.2| ≤ d.1 - c.1 + 1)")]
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

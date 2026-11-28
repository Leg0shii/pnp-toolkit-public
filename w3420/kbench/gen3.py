import sys
from gen import *
N=int(sys.argv[1]); S=states(N)
ch=sum(children(L,False) for L in S)
lst='['+',\n '.join('['+','.join(map(str,L))+']' for L in S)+']'
open('tmpl.lean','w').write(open('pre.txt').read()+f'''
namespace KT
def base : List Nat := [0,16777215,5521457,8532035,3227782,430348,11083800,113184,902208,13501056,15731968,5689661]
def app (l m : List Nat) : List Nat := List.rec m (fun a _ ih => List.cons a ih) l
def len (l : List Nat) : Nat := List.rec 0 (fun _ _ ih => Nat.succ ih) l
/-- repunit: `c` fields of width 25, each = 1 -/
def rep (c : Nat) : Nat := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 25 c)) 1) 33554431
/-- dominators packed: field k (25 bits) = d_k xor 4095 -/
def packC (l : List Nat) : Nat := List.rec 0 (fun d _ ih => Nat.add (Nat.xor d 4095) (Nat.mul 33554432 ih)) l
/-- t is dominated by some packed word: some field of (t xor 16773120)*R &&& QC is zero -/
def domP (t QC R : Nat) : Bool :=
  Bool.rec true false (Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul (Nat.xor t 16773120) R) QC) (Nat.mul 16777215 R)) (Nat.mul 16777216 R)) (Nat.mul 16777216 R))
/-- 12x12 grid of w: bit 13*e + m set iff w has edge bit e and lacks independent bit m -/
def rpat (w : Nat) : Nat :=
  Nat.mul (Nat.land (Nat.mul (Nat.land w 4095) 5445847423328601499764522166702896582657) 11151733894906779683522195341810241573494785)
    (Nat.sub 4095 (Nat.shiftRight w 12))
def orPat (l : List Nat) : Nat := List.rec 0 (fun w _ acc => Nat.lor acc (rpat w)) l
def FULL : Nat := Nat.mul 4095 11151733894906779683522195341810241573494785
/-- child test for the candidate t whose other live words have grid-OR `o`: 1 if t is not dominated and the child covers -/
def child (t QC R o : Nat) : Nat :=
  Bool.rec (Bool.rec 0 1 (Nat.beq (Nat.lor o (rpat t)) FULL)) 0 (domP t QC R)
/-- number of surviving (non-dominated, covering) children `L - u - v + (u op v)` -/
def expand (L : List Nat) : Nat :=
  (fun QC R =>
    List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
      (fun u tl ihU pre =>
        Nat.add
          (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
            (fun v tl2 ihV acc =>
              (fun o => Nat.add (Nat.add (child (Nat.land u v) QC R o) (child (Nat.lor u v) QC R o)) (ihV (Nat.lor acc (rpat v))))
              (Nat.lor acc (orPat tl2)))
            tl pre)
          (ihU (Nat.lor pre (rpat u))))
      L 0)
  (packC (app base L)) (rep (Nat.add 12 (len L)))
def sumL (f : List Nat → Nat) (l : List (List Nat)) : Nat := List.rec 0 (fun a _ ih => Nat.add (f a) ih) l
-- well-founded recursion for comparison
def lenWF (l : List Nat) : Nat := if h : l = [] then 0 else lenWF l.tail + 1
termination_by l.length
decreasing_by cases l <;> simp_all
end KT
set_option maxRecDepth 100000 in
def sts : List (List Nat) := {lst}
def w0 : Bool := Nat.beq (KT.len KT.base) 12
def c7 : Bool := Nat.beq (KT.sumL KT.expand sts) {ch}
def wf : Bool := Nat.beq (KT.lenWF KT.base) 12
#ktime w0
#ktime c7
#eval KT.sumL KT.expand sts
#ktime wf
''')
print(N,'children',ch)

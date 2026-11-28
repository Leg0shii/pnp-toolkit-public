import sys
from gen import *
N=int(sys.argv[1]); S=states(N)
def trans(L):
    c=0
    for i in range(len(L)):
        for j in range(i+1,len(L)):
            for w in (L[i]&L[j], L[i]|L[j]):
                if not any(dom(w,d) for d in [0,ONES]+BASE+L): c+=1
    return c
tt=sum(trans(L) for L in S); cv=sum(1 for L in S if cover(L))
lst='['+',\n '.join('['+','.join(map(str,L))+']' for L in S)+']'
open('simple.lean','w').write(open('pre.txt').read()+f'''
namespace KS
def dom (t d : Nat) : Bool :=
  Bool.rec false (Nat.beq (Nat.land (Nat.land d (Nat.sub 16777215 t)) 16773120) 0)
    (Nat.beq (Nat.land (Nat.land t 4095) (Nat.sub 16777215 d)) 0)
def anyDom (t : Nat) (l : List Nat) : Bool := List.rec false (fun d _ ih => Bool.rec ih true (dom t d)) l
-- same test, words pre-flipped: l holds d xor 4095
def anyDom2 (tf : Nat) (l : List Nat) : Bool := List.rec false (fun dc _ ih => Bool.rec ih true (Nat.beq (Nat.land tf dc) 0)) l
def base : List Nat := [0,16777215,5521457,8532035,3227782,430348,11083800,113184,902208,13501056,15731968,5689661]
def app (l m : List Nat) : List Nat := List.rec m (fun a _ ih => List.cons a ih) l
def flip (l : List Nat) : List Nat := List.rec List.nil (fun a _ ih => List.cons (Nat.xor a 4095) ih) l
def cnt (b : Bool) : Nat := Bool.rec 1 0 b
/-- number of non-dominated candidates u&v, u|v over pairs of L -/
def trans (L : List Nat) : Nat :=
  (fun all => List.rec (motive := fun _ => Nat) 0 (fun u tl ihU => Nat.add (List.rec (motive := fun _ => Nat) 0
      (fun v _ ihV => Nat.add (cnt (anyDom (Nat.land u v) all)) (Nat.add (cnt (anyDom (Nat.lor u v) all)) ihV)) tl) ihU) L)
  (app base L)
def trans2 (L : List Nat) : Nat :=
  (fun all => List.rec (motive := fun _ => Nat) 0 (fun u tl ihU => Nat.add (List.rec (motive := fun _ => Nat) 0
      (fun v _ ihV => Nat.add (cnt (anyDom2 (Nat.xor (Nat.land u v) 16773120) all)) (Nat.add (cnt (anyDom2 (Nat.xor (Nat.lor u v) 16773120) all)) ihV)) tl) ihU) L)
  (flip (app base L))
-- the same with ordinary definitions (structural recursion, notation, &&, List.any)
def dom' (t d : Nat) : Bool := (t &&& 4095 &&& (16777215 - d)) == 0 && ((d &&& (16777215 - t)) &&& 16773120) == 0
def pairs' : List Nat → List (Nat × Nat)
  | [] => []
  | u :: tl => tl.map (fun v => (u, v)) ++ pairs' tl
def trans' (L : List Nat) : Nat :=
  ((pairs' L).map (fun p => (if (base ++ L).any (dom' (p.1 &&& p.2)) then 0 else 1) + (if (base ++ L).any (dom' (p.1 ||| p.2)) then 0 else 1))).sum
-- cover, simple: for every m the OR of the edge parts of the words with bit 12+m clear is 4095
def coverS (L : List Nat) : Bool :=
  Nat.rec true (fun m ih => Bool.rec false ih (Nat.beq (List.rec 0 (fun w _ acc =>
     Nat.lor acc (Bool.rec 0 (Nat.land w 4095) (Nat.beq (Nat.land (Nat.shiftRight w (Nat.add 12 m)) 1) 0))) L) 4095)) 12
-- cover, product form: OR over words of spread(E) * (4095 - I) is full
def O12x12 : Nat := 5445847423328601499764522166702896582657
def O12x13 : Nat := 11151733894906779683522195341810241573494785
def rpat (w : Nat) : Nat := Nat.mul (Nat.land (Nat.mul (Nat.land w 4095) O12x12) O12x13) (Nat.sub 4095 (Nat.shiftRight w 12))
def coverP (L : List Nat) : Bool := Nat.beq (List.rec 0 (fun w _ acc => Nat.lor acc (rpat w)) L) (Nat.mul 4095 O12x13)
-- candidate against ALL dominators at once: QC = sum of (d xor 4095) <<< (25 k); K = repunit; some 25-bit field of (tf*K) &&& QC is 0
def K27 : Nat := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 25 27)) 1) 33554431
def packC (l : List Nat) : Nat := List.rec 0 (fun d _ ih => Nat.add (Nat.xor d 4095) (Nat.mul 33554432 ih)) l
def domP (tf QC M G : Nat) : Bool := Bool.rec true false (Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul tf K27) QC) M) G) G)
def trans3 (L : List Nat) : Nat :=
  (fun QC M G => List.rec (motive := fun _ => Nat) 0 (fun u tl ihU => Nat.add (List.rec (motive := fun _ => Nat) 0
      (fun v _ ihV => Nat.add (cnt (domP (Nat.xor (Nat.land u v) 16773120) QC M G)) (Nat.add (cnt (domP (Nat.xor (Nat.lor u v) 16773120) QC M G)) ihV)) tl) ihU) L)
  (packC (app base L))
  (Nat.mul 16777215 (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 25 (List.rec 12 (fun _ _ ih => Nat.succ ih) L))) 1) 33554431))
  (Nat.mul 16777216 (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 25 (List.rec 12 (fun _ _ ih => Nat.succ ih) L))) 1) 33554431))
def sumL (f : List Nat → Nat) (l : List (List Nat)) : Nat := List.rec 0 (fun a _ ih => Nat.add (f a) ih) l
end KS
set_option maxRecDepth 100000 in
def sts : List (List Nat) := {lst}
def c1 : Bool := Nat.beq (KS.sumL KS.trans sts) {tt}
def c2 : Bool := Nat.beq (KS.sumL KS.trans2 sts) {tt}
def c3 : Bool := Nat.beq (KS.sumL KS.trans' (sts.take 20)) {sum(trans(L) for L in S[:20])}
def c4 : Bool := Nat.beq (KS.sumL (fun L => KS.cnt (KS.coverS L)) sts) {N-cv}
def c5 : Bool := Nat.beq (KS.sumL (fun L => KS.cnt (KS.coverP L)) sts) {N-cv}
def c6 : Bool := Nat.beq (KS.sumL KS.trans3 sts) {tt}
def c0 : Bool := Nat.beq (KS.sumL (fun L => 0) sts) 0
#ktime c0
#ktime c1
#ktime c2
#ktime c3
#ktime c4
#ktime c5
#ktime c6
#eval KS.sumL KS.trans3 sts
''')
print(N,'trans',tt,'cover',cv, 'pairs', sum(len(L)*(len(L)-1) for L in S), 'domtests~', sum(len(L)*(len(L)-1)*(12+len(L)) for L in S))

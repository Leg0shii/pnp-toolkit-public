import Mathlib
open Lean Elab Command Meta
def rssAnon : IO Nat := do
  let s ← IO.FS.readFile "/proc/self/status"
  for l in (s.splitOn "\n").map (·.replace "\t" " ") do
    if l.startsWith "RssAnon" then
      return ((l.splitOn " ").filterMap (·.toNat?)).headD 0 / 1024
  return 0
elab "#ktime " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkConst n) (mkConst ``true)
  let value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  let decl := Declaration.thmDecl { name := n ++ `kt, levelParams := [], type, value }
  let env ← getEnv
  let m0 ← rssAnon
  let t0 ← IO.monoNanosNow
  let r := env.toKernelEnv.addDeclCore 0 0 decl none
  let ok := match r with | .ok _ => "ok" | .error _ => "FAIL"
  let t1 ← IO.monoNanosNow
  let m1 ← rssAnon
  logInfo m!"KT {n} {ok} {(t1 - t0) / 1000000} ms  rssAnon {m0} -> {m1} MB"

def allN (g : Nat → Bool) (n : Nat) : Bool :=
  Nat.rec true (fun n ih => Bool.rec false ih (g n)) n
-- tree recursion: all g on [lo, lo + 2^k)
def allT (g : Nat → Bool) (k lo : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun lo => g lo)
    (fun k ih lo => Bool.rec false (ih (Nat.add lo (Nat.pow 2 k))) (ih lo)) k lo
-- list recursion
def allL (g : Nat → Bool) (l : List Nat) : Bool :=
  List.rec true (fun a _ ih => Bool.rec false ih (g a)) l
def allLs (g : Nat → Bool) : List Nat → Bool
  | [] => true
  | a :: l => Bool.rec false (allLs g l) (g a)
def L100 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,
  1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50]
def f0 : Bool := allN (fun _ => true) 100000
def f1 : Bool := allN (fun i => allN (fun _ => true) 316) 316
def f1b : Bool := allN (fun i => allN (fun j => Nat.ble j i) 316) 316
def f2 : Bool := allT (fun _ => true) 17 0
def f3 : Bool := allN (fun i => allL (fun a => Nat.ble a (Nat.add i 100)) L100) 1000
def f4 : Bool := allN (fun i => allLs (fun a => Nat.ble a (Nat.add i 100)) L100) 1000
def f5 : Bool := allN (fun i => List.all L100 (fun a => Nat.ble a (Nat.add i 100))) 1000
def f6 : Bool := allN (fun i => decide (∀ a ∈ L100, a ≤ i + 100)) 1000
#ktime f0
#ktime f1
#ktime f1b
#ktime f2
#ktime f3
#ktime f4
#ktime f5
#ktime f6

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
def ones (c s : Nat) : Nat := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul s c)) 1) (Nat.sub (Nat.pow 2 s) 1)
def A : Nat := Nat.mul 123456789123456789 (ones 225 870)
def B : Nat := Nat.mul 987654321987654321 (ones 3000 65)
def S : Nat := Nat.mul (Nat.sub (Nat.pow 2 675) 12345) (ones 3 64)
def r0 : Bool := allN (fun n => Nat.ble (Nat.land n 1) 1) 2000
def r1 : Bool := allN (fun n => Nat.ble (Nat.land (Nat.land (Nat.add A n) B) 1) 1) 2000
def r2 : Bool := allN (fun n => Nat.ble (Nat.land (Nat.land (Nat.land (Nat.land (Nat.land (Nat.add A n) B) (Nat.add B n)) (Nat.add A (Nat.mul 2 n))) (Nat.add B (Nat.mul 3 n))) 1) 1) 2000
def r3 : Bool := allN (fun n => Nat.ble (Nat.land (Nat.lor (Nat.add A n) B) 1) 1) 2000
def r4 : Bool := allN (fun n => Nat.ble (Nat.land (Nat.xor (Nat.add A n) B) 1) 1) 2000
def r5 : Bool := allN (fun n => Nat.ble (Nat.land (Nat.add (Nat.add A n) B) 1) 1) 2000
def r6 : Bool := allN (fun n => Nat.ble (Nat.land (Nat.sub (Nat.add B n) A) 1) 1) 2000
def r7 : Bool := allN (fun n => Nat.ble (Nat.land (Nat.shiftLeft (Nat.add A n) 6090) 1) 1) 2000
def r8 : Bool := allN (fun n => Nat.ble (Nat.land (Nat.shiftRight (Nat.add A n) 864) 1) 1) 2000
def r9 : Bool := allN (fun n => Nat.ble (Nat.land (Nat.mul (Nat.add S n) A) 1) 1) 2000
def r10 : Bool := allN (fun n => Nat.ble (Nat.land (Nat.mod (Nat.add A n) (Nat.sub (Nat.pow 2 870) 1)) 1) 1) 2000
def r11 : Bool := allN (fun n => Nat.ble (Nat.land (Nat.mul (Nat.add (Nat.pow 2 870) n) A) 1) 1) 2000
#ktime r0
#ktime r1
#ktime r2
#ktime r3
#ktime r4
#ktime r5
#ktime r6
#ktime r7
#ktime r8
#ktime r9
#ktime r10
#ktime r11

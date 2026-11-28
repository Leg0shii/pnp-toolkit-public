import Mathlib
open Lean Elab Command Meta
elab "#ktime " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkConst n) (mkConst ``true)
  let value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  let decl := Declaration.thmDecl { name := n ++ `kt, levelParams := [], type, value }
  let env ← getEnv
  let t0 ← IO.monoNanosNow
  let r := env.toKernelEnv.addDeclCore 0 0 decl none
  let ok := match r with | .ok _ => "ok" | .error _ => "FAIL"
  let t1 ← IO.monoNanosNow
  logInfo m!"KT {n} {ok} {(t1 - t0) / 1000000} ms"

def dom2 (t d : Nat) : Bool :=
  Bool.rec false (Nat.beq (Nat.land (Nat.land d (Nat.sub 16777215 t)) 16773120) 0)
    (Nat.beq (Nat.land (Nat.land t 4095) (Nat.sub 16777215 d)) 0)
-- and-chain loop: all n iterations must give `g n = true`; no accumulator
def allN (g : Nat → Bool) (n : Nat) : Bool :=
  Nat.rec true (fun n ih => Bool.rec false ih (g n)) n
def allN' (g : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => g n && allN' g n
def e0 : Bool := allN (fun _ => true) 100000
def e0' : Bool := allN' (fun _ => true) 100000
def e1 : Bool := allN (fun n => Nat.ble n 100000) 100000
def e2 : Bool := allN (fun n => Nat.ble (Nat.land (Nat.xor n 43690) 255) 100000) 100000
def e3 : Bool := allN (fun n => Bool.rec true true (dom2 (Nat.xor 11184810 n) 5592405)) 100000
def e4 : Bool := allN (fun n => Bool.rec true true (dom2 (Nat.xor 11184810 n) 5592405)) 400000
#ktime e0
#ktime e0'
#ktime e1
#ktime e2
#ktime e3
#ktime e4

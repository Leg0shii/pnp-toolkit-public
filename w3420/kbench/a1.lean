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

-- dominance test, plain operators
def dom1 (t d : Nat) : Bool :=
  (t &&& 4095 &&& (16777215 - d)) == 0 && ((d &&& (16777215 - t)) &&& 16773120) == 0
-- raw Nat ops
def dom2 (t d : Nat) : Bool :=
  Bool.rec false (Nat.beq (Nat.land (Nat.land d (Nat.sub 16777215 t)) 16773120) 0)
    (Nat.beq (Nat.land (Nat.land t 4095) (Nat.sub 16777215 d)) 0)
-- loop n times (structural on Nat), xor-ing the counter so terms differ; count failures
def loop1 (f : Nat → Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n+1, d, acc => loop1 f n d (if f (Nat.xor 11184810 (n * 2654435 % 16777216)) d then acc + 1 else acc)
def loop2 (f : Nat → Nat → Bool) (n d : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
    (fun n ih acc => ih (Bool.rec acc (Nat.succ acc) (f (Nat.xor 11184810 (Nat.mod (Nat.mul n 2654435) 16777216)) d))) n 0
def c1 : Bool := Nat.ble (loop1 dom1 2000 5592405 0) 2000
def c2 : Bool := Nat.ble (loop1 dom2 2000 5592405 0) 2000
def c3 : Bool := Nat.ble (loop2 dom1 2000 5592405) 2000
def c4 : Bool := Nat.ble (loop2 dom2 2000 5592405) 2000
def c5 : Bool := Nat.ble (loop2 dom2 20000 5592405) 20000
#ktime c1
#ktime c2
#ktime c3
#ktime c4
#ktime c5

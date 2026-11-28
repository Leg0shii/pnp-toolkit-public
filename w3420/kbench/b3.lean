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
def big (w : Nat) (g : Nat → Nat → Bool) : Bool :=
  allN (fun n => g (Nat.div (Nat.sub (Nat.pow 2 w) 1) 3) n) 20000
def big' (g : Nat → Nat → Bool) : Bool :=
  allN (fun n => g (Nat.div (Nat.sub (Nat.pow 2 700) 1) 3) n) 20000
def big'' (w : Nat)  : Bool :=
  allN (fun n => (fun W n => Nat.ble (Nat.land (Nat.lor (Nat.xor (Nat.land (Nat.lor (Nat.xor (Nat.land (Nat.add W n) W) n) 3) W) 43690) 12) 4095) 100000) (Nat.div (Nat.sub (Nat.pow 2 w) 1) 3) n) 20000
def q0 : Bool := allN (fun n => (fun W n => Nat.ble (Nat.land (Nat.lor (Nat.xor (Nat.land (Nat.lor (Nat.xor (Nat.land (Nat.add W n) W) n) 3) W) 43690) 12) 4095) 100000) (Nat.div (Nat.sub (Nat.pow 2 700) 1) 3) n) 20000
def q1 : Bool := big 700 (fun W n => Nat.ble (Nat.land (Nat.lor (Nat.xor (Nat.land (Nat.lor (Nat.xor (Nat.land (Nat.add W n) W) n) 3) W) 43690) 12) 4095) 100000)
def q2 : Bool := big' (fun W n => Nat.ble (Nat.land (Nat.lor (Nat.xor (Nat.land (Nat.lor (Nat.xor (Nat.land (Nat.add W n) W) n) 3) W) 43690) 12) 4095) 100000)
def q3 : Bool := big'' 700
#ktime q0
#ktime q1
#ktime q2
#ktime q3

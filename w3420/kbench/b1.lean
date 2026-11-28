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
def g0 : Bool := allN (fun _ => true) 20000
def g1 : Bool := allN (fun n => Nat.ble (Nat.land n 255) 100000) 20000
def g8 : Bool := allN (fun n => Nat.ble (Nat.land (Nat.lor (Nat.xor (Nat.land (Nat.lor (Nat.xor (Nat.land (Nat.add n 77) 65535) 21845) 3) 16383) 43690) 12) 4095) 100000) 20000
-- same 8 ops through the notation (instance unfolding)
def h8 : Bool := allN (fun n => (((((((n + 77) &&& 65535) ^^^ 21845) ||| 3) &&& 16383) ^^^ 43690) ||| 12) &&& 4095 ≤ 100000) 20000
def h8b : Bool := allN (fun n => ((((((((n + 77) &&& 65535) ^^^ 21845) ||| 3) &&& 16383) ^^^ 43690) ||| 12) &&& 4095).ble 100000) 20000
-- big operands: W bits
def big (w : Nat) (g : Nat → Nat → Bool) : Bool :=
  allN (fun n => g (Nat.div (Nat.sub (Nat.pow 2 w) 1) 3) n) 100000
def k1 : Bool := big 700 (fun W n => Nat.ble (Nat.land (Nat.lor (Nat.xor (Nat.land (Nat.lor (Nat.xor (Nat.land (Nat.add W n) W) n) 3) W) 43690) 12) 4095) 100000)
def k2 : Bool := big 20000 (fun W n => Nat.ble (Nat.land (Nat.lor (Nat.xor (Nat.land (Nat.lor (Nat.xor (Nat.land (Nat.add W n) W) n) 3) W) 43690) 12) 4095) 100000)
def k3 : Bool := (fun g : Nat → Nat → Bool => allN (fun n => g (Nat.div (Nat.sub (Nat.pow 2 500000) 1) 3) n) 1000) (fun W n => Nat.ble (Nat.land (Nat.lor (Nat.xor (Nat.land (Nat.lor (Nat.xor (Nat.land (Nat.add W n) W) n) 3) W) 43690) 12) 4095) 4095)
-- multiplication / shift / mod on 700-bit and 20000-bit
def m1 : Bool := big 700 (fun W n => Nat.ble (Nat.land (Nat.shiftRight (Nat.mul W (Nat.add n 3)) 25) 4095) 4095)
def m2 : Bool := big 20000 (fun W n => Nat.ble (Nat.land (Nat.shiftRight (Nat.mul W (Nat.add n 3)) 25) 4095) 4095)
def m3 : Bool := big 20000 (fun W n => Nat.ble (Nat.mod (Nat.div W (Nat.pow 2 (Nat.mul 25 (Nat.mod n 700)))) 33554432) 33554432)
def m4 : Bool := big 20000 (fun W n => Nat.ble (Nat.land (Nat.shiftRight W (Nat.mul 25 (Nat.mod n 700))) 33554431) 33554432)
def m5 : Bool := big 20000 (fun W n => Nat.ble (Nat.land (W >>> (25 * (n % 700))) 33554431) 33554432)
def m6 : Bool := big 20000 (fun W n => Nat.testBit W (2 * (n % 700)))
#ktime g0
#ktime g1
#ktime g8
#ktime h8
#ktime h8b
#ktime k1
#ktime k2
#ktime k3
#ktime m1
#ktime m2
#ktime m3
#ktime m4
#ktime m5
#ktime m6

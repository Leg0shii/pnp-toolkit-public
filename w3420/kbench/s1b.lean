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

namespace KB
def ones (c s : Nat) : Nat := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul s c)) 1) (Nat.sub (Nat.pow 2 s) 1)
def f4 (y : Nat) : Nat := Nat.land (Nat.mul y 33825) 266305
def col6 (x : Nat) : Nat :=
  Nat.lor (f4 (Nat.land x 15)) (Nat.lor (Nat.shiftLeft (f4 (Nat.land (Nat.shiftRight x 4) 15)) 24) (Nat.shiftLeft (f4 (Nat.shiftRight x 8)) 48))
def O12x72 : Nat := ones 12 72
def O12x71 : Nat := ones 12 71
def O12x6 : Nat := ones 12 6
def colPat (w : Nat) : Nat := Nat.mul (col6 (Nat.sub 4095 (Nat.shiftRight w 12))) O12x72
def rowPat (w : Nat) : Nat := Nat.mul (Nat.land (Nat.mul (Nat.land w 4095) O12x71) O12x72) O12x6
-- constants (each a closed term; the kernel evaluates it once per theorem)
def ONESG : Nat := ones 225 870
def K25 : Nat := ones 27 25
def MULI25 : Nat := ones 15 13025
def MSKI25 : Nat := Nat.mul 33554431 (ones 15 13050)
def REPI25 : Nat := Nat.mul (ones 15 870) K25
def MULJ25 : Nat := ones 15 845
def MSKJ25 : Nat := Nat.mul 33554431 (ones 15 870)
def REPJ25 : Nat := Nat.mul K25 (ones 15 13050)
def BASEQ : Nat := 26581752408061464231489625664695299520028975771806853799895402967600359424141868248450968338991612637520217111076527530120013939056005141710640403931124747844043809468545797196850253059137951420209168384
def EMQ : Nat := Nat.mul 4095 K25
def IMR : Nat := Nat.mul (Nat.mul 16773120 K25) ONESG
def M24R : Nat := Nat.mul (Nat.mul 16777215 K25) ONESG
def GDR : Nat := Nat.mul (Nat.mul 16777216 K25) ONESG
def FILLD : Nat := Nat.mul (Nat.sub (Nat.sub (Nat.pow 2 675) 1) (Nat.mul 16777216 K25)) ONESG
def TOPD : Nat := Nat.mul (Nat.pow 2 675) ONESG
def MULIG : Nat := ones 15 12180
def MSKIG : Nat := Nat.mul (Nat.sub (Nat.pow 2 870) 1) (ones 15 13050)
def REPIG : Nat := ones 15 870
def REPJG : Nat := ones 15 13050
def CELL1 : Nat := ones 144 6
def CELL2 : Nat := Nat.mul 2 CELL1
def B5R : Nat := Nat.mul (Nat.mul 32 CELL1) ONESG
def FILLC : Nat := Nat.mul (Nat.sub (Nat.sub (Nat.pow 2 864) 1) (Nat.mul 32 CELL1)) ONESG
def TOPC : Nat := Nat.mul (Nat.pow 2 864) ONESG
def C29 : Nat := Nat.mul (Nat.mul 29 CELL1) ONESG
def TRI : Nat := Nat.rec 0 (fun j ih => Nat.add ih (Nat.mul (Nat.pow 2 (Nat.add (Nat.mul 870 j) 864)) (ones j 13050))) 15
-- number of set bits of a sparse mask (fuel = upper bound)
def pc (fuel S : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ ih S => Bool.rec (Nat.succ (ih (Nat.sub S (Nat.pow 2 (Nat.log2 S))))) 0 (Nat.beq S 0)) fuel S
def domS (T DK : Nat) : Nat :=
  Nat.shiftLeft (Nat.land (Nat.add (Nat.lor (Nat.land (Nat.add (Nat.land (Nat.xor T IMR) DK) M24R) GDR) FILLD) ONESG) TOPD) 189
def cov (X : Nat) : Nat :=
  Nat.land (Nat.add (Nat.lor (Nat.land (Nat.add X C29) B5R) FILLC) ONESG) TOPC
/-- number of children of the state (n live words; packs P PE PC, count grid C); `keep`: also the keep variants -/
def expand (keep : Bool) (n P PE PC C : Nat) : Nat :=
  (fun WI WJ DK EI EJ CI CJ TRIn =>
    (fun SA SO RI RJ RTA RTO =>
      (fun X0 =>
        (fun XA XO =>
          Nat.add (Nat.add (pc 450 (Nat.land SA (cov XA))) (pc 450 (Nat.land SO (cov XO))))
            (Bool.rec 0
              (Nat.add
                (Nat.add (Nat.add (pc 450 (Nat.land SA (cov (Nat.add XA RI)))) (pc 450 (Nat.land SA (cov (Nat.add XA RJ)))))
                  (pc 450 (Nat.land SA (cov (Nat.add (Nat.add XA RI) RJ)))))
                (Nat.add (Nat.add (pc 450 (Nat.land SO (cov (Nat.add XO RI)))) (pc 450 (Nat.land SO (cov (Nat.add XO RJ)))))
                  (pc 450 (Nat.land SO (cov (Nat.add (Nat.add XO RI) RJ))))))
              keep))
        (Nat.add X0 RTA) (Nat.add X0 RTO))
      (Nat.sub (Nat.sub (Nat.mul (Nat.add C CELL2) ONESG) RI) RJ))
    (Nat.land (domS (Nat.land WI WJ) DK) TRIn) (Nat.land (domS (Nat.lor WI WJ) DK) TRIn)
    (Nat.land EI CI) (Nat.land EJ CJ)
    (Nat.land (Nat.land EI EJ) (Nat.lor CI CJ)) (Nat.land (Nat.lor EI EJ) (Nat.land CI CJ)))
  (Nat.mul (Nat.land (Nat.mul P MULI25) MSKI25) REPI25)
  (Nat.mul (Nat.land (Nat.mul P MULJ25) MSKJ25) REPJ25)
  (Nat.mul (Nat.xor (Nat.add P BASEQ) EMQ) ONESG)
  (Nat.mul (Nat.land (Nat.mul PE MULIG) MSKIG) REPIG)
  (Nat.mul PE REPJG)
  (Nat.mul (Nat.land (Nat.mul PC MULIG) MSKIG) REPIG)
  (Nat.mul PC REPJG)
  (Nat.land TRI (Nat.mul (Nat.sub (Nat.pow 2 (Nat.mul 870 n)) 1) REPJG))
/-- build the internal form of a state from its word list, then call `k` -/
def withState (ws : List Nat) (k : Nat → Nat → Nat → Nat → Nat → Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat) (fun n P PE PC C => k n P PE PC C)
    (fun w _ ih n P PE PC C =>
      ih (Nat.succ n) (Nat.add P (Nat.shiftLeft w (Nat.mul 25 n)))
        (Nat.add PE (Nat.shiftLeft (rowPat w) (Nat.mul 870 n)))
        (Nat.add PC (Nat.shiftLeft (colPat w) (Nat.mul 870 n)))
        (Nat.add C (Nat.land (rowPat w) (colPat w))))
    ws 0 0 0 0 0
def sumL (f : List Nat → Nat) (l : List (List Nat)) : Nat :=
  List.rec 0 (fun a _ ih => Nat.add (f a) ih) l
end KB

def sts : List (List Nat) := [[5521457,430348,11083800,113184,902208,13501056,15731968,5689661,8532039,3227783],
 [5521457,430348,11083800,113184,902208,13501056,15731968,5689661,8532163,3227783],
 [8532035,430348,11083800,113184,13501056,15731968,5689661,3227814,902209],
 [8532035,430348,11083800,113184,902208,13501056,15731968,5689661,3227783,3227814],
 [8532035,11083800,113184,902208,13501056,15731968,5689661,3227783,7684279,430349],
 [8532035,430348,113184,902208,13501056,15731968,5689661,3227783,11083832],
 [8532035,3227782,430348,11083800,902208,13501056,15731968,5689661,7684279,113185],
 [5521457,430348,11083800,113184,902208,13501056,15731968,5689661,8532291,3227783],
 [8532035,430348,11083800,113184,902208,13501056,15731968,5689661,3227814,3227815],
 [5521457,8532035,113184,902208,13501056,15731968,3227783,430349,24]]
def tot : Nat := KB.sumL (fun ws => KB.withState ws (KB.expand true)) sts
def chk : Bool := Nat.beq tot 741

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

namespace PEqualNP.Outside.L_meta_3420

-- Words are naturals below 2^24.  Bits 0..11 are edge rows, bits 12..23 independent rows.

/-- dominance test: `d` has every edge bit of `w` and no independent bit outside `w`. -/
def domN (w d : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.land w 4095) (Nat.sub 16777215 d)) 0 &&
  Nat.beq (Nat.land (Nat.land d (Nat.sub 16777215 w)) 16773120) 0

/-- the blocking relation: dominance (`m = true`) or plain equality (`m = false`). -/
def blk (m : Bool) (w d : ℕ) : Bool := cond m (domN w d) (Nat.beq w d)

def base10 : List ℕ :=
  [113184, 430348, 902208, 3227782, 5521457, 5689661, 8532035, 11083800, 13501056, 15731968]

def base12 : List ℕ := 0 :: 16777215 :: base10

theorem land_compl (w : ℕ) : w &&& (16777215 - w) = 0 := by
  rcases lt_or_ge w (2 ^ 24) with h | h
  · apply Nat.eq_of_testBit_eq
    intro i
    have e : 16777215 - w = 2 ^ 24 - (w + 1) := by omega
    rw [e, Nat.testBit_and, Nat.testBit_two_pow_sub_succ h]
    cases w.testBit i <;> simp
  · have e : 16777215 - w = 0 := by omega
    simp [e]

theorem domN_refl (w : ℕ) : domN w w = true := by
  have h := land_compl w
  have h1 : Nat.land (Nat.land w 4095) (Nat.sub 16777215 w) = 0 := by
    show (w &&& 4095) &&& (16777215 - w) = 0
    rw [Nat.and_right_comm, h]; simp
  have h2 : Nat.land (Nat.land w (Nat.sub 16777215 w)) 16773120 = 0 := by
    show (w &&& (16777215 - w)) &&& 16773120 = 0
    rw [h]; simp
  unfold domN
  rw [h1, h2]
  rfl

theorem blk_refl (m : Bool) (w : ℕ) : blk m w w = true := by
  cases m
  · simp [blk]
  · simp [blk, domN_refl]

/-- abstract reachability of the final live set `{4095}` from live set `D` within `k` steps. -/
inductive Reach (m : Bool) : Finset ℕ → ℕ → Prop
  | done (k : ℕ) : Reach m {4095} k
  | step (D : Finset ℕ) (k u v w : ℕ) (ka kb : Bool) :
      u ∈ D → v ∈ D → (w = u &&& v ∨ w = u ||| v) →
      (∀ d ∈ D, blk m w d = false) → (∀ d ∈ base12, blk m w d = false) →
      Reach m (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k →
      Reach m D (k + 1)

theorem Reach.mono {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) : Reach m D (k + 1) := by
  induction h with
  | done k => exact Reach.done _
  | step D k u v w ka kb hu hv hw hd hb _ ih => exact Reach.step D (k + 1) u v w ka kb hu hv hw hd hb ih

theorem Reach.mono_le {m : Bool} {D : Finset ℕ} {k k' : ℕ} (hk : k ≤ k') (h : Reach m D k) :
    Reach m D k' := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ih.mono

theorem Reach.zero {m : Bool} {D : Finset ℕ} (h : Reach m D 0) : D = {4095} := by
  cases h
  rfl

theorem Reach.inv' {m : Bool} {D : Finset ℕ} {k' : ℕ} (h : Reach m D k') : ∀ k : ℕ, k' = k + 1 →
    D = {4095} ∨ ∃ (u v w : ℕ) (ka kb : Bool), u ∈ D ∧ v ∈ D ∧ (w = u &&& v ∨ w = u ||| v) ∧
      (∀ d ∈ D, blk m w d = false) ∧ (∀ d ∈ base12, blk m w d = false) ∧
      Reach m (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k := by
  induction h with
  | done k0 => intro _ _; exact Or.inl rfl
  | step D k0 u v w ka kb hu hv hw hd hb hr _ =>
    intro k hk
    obtain rfl : k0 = k := by omega
    exact Or.inr ⟨u, v, w, ka, kb, hu, hv, hw, hd, hb, hr⟩

theorem Reach.inv {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D (k + 1)) :
    D = {4095} ∨ ∃ (u v w : ℕ) (ka kb : Bool), u ∈ D ∧ v ∈ D ∧ (w = u &&& v ∨ w = u ||| v) ∧
      (∀ d ∈ D, blk m w d = false) ∧ (∀ d ∈ base12, blk m w d = false) ∧
      Reach m (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k :=
  h.inv' k rfl

theorem Reach.card {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) : D.card ≤ k + 1 := by
  induction h with
  | done k => simp
  | step D k u v w ka kb hu hv hw hd hb _ ih =>
    have hwD : w ∉ D := fun hm => by
      have := hd w hm
      rw [blk_refl] at this
      exact Bool.noConfusion this
    have hwF : w ∉ D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwD (Finset.mem_of_mem_filter _ hm)
    rw [Finset.card_insert_of_notMem hwF] at ih
    have hsub : D ⊆ insert u (insert v
        (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) := by
      intro x hx
      by_cases h1 : x = u
      · simp [h1]
      by_cases h2 : x = v
      · simp [h2]
      simp [hx, h1, h2]
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_insert_le u (insert v
        (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))))
    have h4 := Finset.card_insert_le v
        (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))
    omega

theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]

theorem Reach.sep {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) (e i : ℕ) (he : e < 12)
    (hi : 12 ≤ i) : ∃ w ∈ D, w.testBit e = true ∧ w.testBit i = false := by
  induction h with
  | done k =>
    refine ⟨4095, by simp, ?_, ?_⟩
    · rw [tb4095]; simpa using he
    · rw [tb4095]; simpa using hi
  | step D k u v w ka kb hu hv hw hd hb _ ih =>
    obtain ⟨x, hx, h1, h2⟩ := ih
    rcases Finset.mem_insert.mp hx with hxw | hx
    · subst hxw
      rcases hw with hw | hw
      · subst hw
        rw [Nat.testBit_and] at h1 h2
        cases hum : u.testBit i
        · exact ⟨u, hu, by simp_all, hum⟩
        · exact ⟨v, hv, by simp_all, by simp_all⟩
      · subst hw
        rw [Nat.testBit_or] at h1 h2
        cases hue : u.testBit e
        · exact ⟨v, hv, by simp_all, by simp_all⟩
        · exact ⟨u, hu, hue, by simp_all⟩
    · exact ⟨x, Finset.mem_of_mem_filter _ hx, h1, h2⟩

-- the computable checker

def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl

/-- the rectangle of `x`: bit `12 * e + i` is set when `x` has edge bit `e` and lacks
independent bit `12 + i`. -/
def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)

def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12

theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp

theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]

theorem sep_bit {m : Bool} {D : Finset ℕ} {k : ℕ} (hR : Reach m D k) (p : ℕ) (hp : p < 144) :
    ∃ x ∈ D, (rectW x).testBit p = true := by
  obtain ⟨x, hx, h1, h2⟩ := hR.sep (p / 12) (12 + p % 12) (by omega) (by omega)
  refine ⟨x, hx, ?_⟩
  have := rectW_tb x (p / 12) (p % 12) (by omega) (Nat.mod_lt _ (by norm_num)) h1 h2
  rwa [Nat.div_add_mod] at this

def full : ℕ := 22300745198530623141535718272648361505980415

theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]

/-- cover test on the union `c` of rectangles. -/
def covR (c : ℕ) : Bool := Nat.beq (Nat.land c full) full

theorem covR_of (c : ℕ) (h : ∀ p, p < 144 → c.testBit p = true) : covR c = true := by
  have e : Nat.land c full = full := by
    show c &&& full = full
    rw [full_eq]
    apply Nat.eq_of_testBit_eq
    intro p
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hp : p < 144
    · simp [hp, h p hp]
    · simp [hp]
  unfold covR
  rw [e]
  exact Nat.beq_refl _

def orR : List ℕ → ℕ
  | [] => 0
  | x :: l => Nat.lor (rectW x) (orR l)

theorem orR_tb (p : ℕ) : ∀ l : List ℕ, ∀ x ∈ l, (rectW x).testBit p = true →
    (orR l).testBit p = true := by
  intro l
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    intro x hx h
    show (rectW a ||| orR l).testBit p = true
    rw [Nat.testBit_or]
    rcases List.mem_cons.mp hx with hxa | hx
    · rw [← hxa, h]; rfl
    · rw [ih x hx h]; simp

theorem cover_sound {m : Bool} {l : List ℕ} {k : ℕ} (h : covR (orR l) = false) :
    ¬ Reach m l.toFinset k := by
  intro hR
  have : covR (orR l) = true := by
    apply covR_of
    intro p hp
    obtain ⟨x, hx, hb⟩ := sep_bit hR p hp
    exact orR_tb p l x (List.mem_toFinset.mp hx) hb
  rw [h] at this
  exact Bool.noConfusion this

def allFinal : List ℕ → Bool
  | [] => true
  | a :: l => Nat.beq a 4095 && allFinal l

theorem allFinal_of : ∀ l : List ℕ, (∀ a ∈ l, a = 4095) → allFinal l = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    have ha := h a (List.mem_cons_self)
    simp only [allFinal, ha, Bool.and_eq_true]
    exact ⟨rfl, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))⟩

theorem notFinal {l : List ℕ} (h : allFinal l = false) : l.toFinset ≠ {4095} := by
  intro he
  have : allFinal l = true := by
    apply allFinal_of
    intro a ha
    have : a ∈ l.toFinset := List.mem_toFinset.mpr ha
    rw [he] at this
    exact Finset.mem_singleton.mp this
  rw [h] at this
  exact Bool.noConfusion this

/-- sorted insertion (only `Perm` to `w :: l` matters for soundness). -/
def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | a :: l => cond (Nat.blt w a) (w :: a :: l) (a :: ins w l)

theorem ins_perm (w : ℕ) : ∀ l : List ℕ, (ins w l).Perm (w :: l) := by
  intro l
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih =>
    unfold ins
    cases Nat.blt w a
    · exact (List.Perm.cons a ih).trans (List.Perm.swap w a l)
    · exact List.Perm.refl _

def sortedFrom (a : ℕ) : List ℕ → Bool
  | [] => true
  | b :: l => Nat.blt a b && sortedFrom b l

def sortedB : List ℕ → Bool
  | [] => true
  | a :: l => sortedFrom a l

theorem sortedFrom_lt : ∀ (l : List ℕ) (a : ℕ), sortedFrom a l = true → ∀ x ∈ l, a < x := by
  intro l
  induction l with
  | nil => intro a _ x hx; simp at hx
  | cons b l ih =>
    intro a h x hx
    simp only [sortedFrom, Bool.and_eq_true] at h
    have hab : a < b := by simpa [Nat.blt_eq] using h.1
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hab
    · exact lt_trans hab (ih b h.2 x hx)

theorem sortedFrom_nodup : ∀ (l : List ℕ) (a : ℕ), sortedFrom a l = true → (a :: l).Nodup := by
  intro l
  induction l with
  | nil => intro a _; simp
  | cons b l ih =>
    intro a h
    have hlt := sortedFrom_lt (b :: l) a h
    simp only [sortedFrom, Bool.and_eq_true] at h
    refine List.nodup_cons.mpr ⟨fun hm => lt_irrefl a (hlt a hm), ih b h.2⟩

theorem sortedB_nodup {l : List ℕ} (h : sortedB l = true) : l.Nodup := by
  cases l with
  | nil => simp
  | cons a l => exact sortedFrom_nodup l a h

/-- certificate tables: binary search trees of states (soundness does not need the order). -/
abbrev Tree : Type := BinaryTree (List ℕ)

def lcmp : List ℕ → List ℕ → Ordering
  | [], [] => Ordering.eq
  | [], _ :: _ => Ordering.lt
  | _ :: _, [] => Ordering.gt
  | a :: x, b :: y => cond (Nat.blt a b) Ordering.lt (cond (Nat.blt b a) Ordering.gt (lcmp x y))

theorem lcmp_eq : ∀ (x y : List ℕ), lcmp x y = Ordering.eq → x = y := by
  intro x
  induction x with
  | nil => intro y h; cases y with
    | nil => rfl
    | cons b y => simp [lcmp] at h
  | cons a x ih =>
    intro y h
    cases y with
    | nil => simp [lcmp] at h
    | cons b y =>
      unfold lcmp at h
      cases h1 : Nat.blt a b
      · cases h2 : Nat.blt b a
        · rw [h1, h2] at h
          have e1 : ¬ a < b := by rw [← Nat.blt_eq, h1]; simp
          have e2 : ¬ b < a := by rw [← Nat.blt_eq, h2]; simp
          have : a = b := by omega
          rw [this, ih y h]
        · rw [h1, h2] at h; simp at h
      · rw [h1] at h; simp at h

def thas : Tree → List ℕ → Bool
  | BinaryTree.nil, _ => false
  | BinaryTree.node key l r, x =>
    match lcmp x key with
    | Ordering.lt => thas l x
    | Ordering.eq => true
    | Ordering.gt => thas r x

def tall (p : List ℕ → Bool) : Tree → Bool
  | BinaryTree.nil => true
  | BinaryTree.node key l r => p key && tall p l && tall p r

theorem thas_all (p : List ℕ → Bool) : ∀ (t : Tree) (x : List ℕ), tall p t = true →
    thas t x = true → p x = true := by
  intro t
  induction t with
  | nil => intro x _ h; simp [thas] at h
  | node key l r ihl ihr =>
    intro x ha hh
    simp only [tall, Bool.and_eq_true] at ha
    unfold thas at hh
    cases hc : lcmp x key
    · rw [hc] at hh; exact ihl x ha.1.2 hh
    · rw [lcmp_eq x key hc]; exact ha.1.1
    · rw [hc] at hh; exact ihr x ha.2 hh

/-- `closed`: the state `l` with `k` steps left certainly cannot reach the target. -/
def closed (prev : Tree) (k : ℕ) (l : List ℕ) : Bool :=
  Nat.blt (Nat.succ k) l.length || !(covR (orR l)) || (Nat.beq k 0 && !(allFinal l)) || thas prev l

def Inv (m : Bool) (prev : Tree) (k : ℕ) : Prop :=
  ∀ x : List ℕ, thas prev x = true → ¬ Reach m x.toFinset k

theorem closed_sound {m : Bool} {prev : Tree} {k : ℕ} {l : List ℕ} (hnd : l.Nodup)
    (hinv : Inv m prev k) (h : closed prev k l = true) : ¬ Reach m l.toFinset k := by
  intro hR
  simp only [closed, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ((h | h) | h) | h
  · have h1 : k + 1 < l.length := by simpa [Nat.blt_eq] using h
    have h2 := hR.card
    rw [List.toFinset_card_of_nodup hnd] at h2
    omega
  · exact cover_sound h hR
  · have hk : k = 0 := Nat.eq_of_beq_eq_true h.1
    subst hk
    exact notFinal h.2 hR.zero
  · exact hinv l h hR

theorem beq_false_iff (x u : ℕ) : Nat.beq x u = false ↔ x ≠ u := by
  constructor
  · intro h he
    rw [he, Nat.beq_refl] at h
    exact Bool.noConfusion h
  · intro h
    cases hb : Nat.beq x u
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

def remF (ka kb : Bool) (u v x : ℕ) : Bool := (ka || !(Nat.beq x u)) && (kb || !(Nat.beq x v))

/-- soundness of a pruning rule: a state that can reach the target passes the test. -/
def PruneOK (m : Bool) (P : List ℕ → ℕ → Bool) : Prop :=
  ∀ (l : List ℕ) (k : ℕ), l.Nodup → Reach m l.toFinset k → P l k = true

theorem PruneOK.and {m : Bool} {P Q : List ℕ → ℕ → Bool} (hP : PruneOK m P) (hQ : PruneOK m Q) :
    PruneOK m (fun l k => P l k && Q l k) := by
  intro l k hnd hR
  simp only [hP l k hnd hR, hQ l k hnd hR, Bool.and_self]

def lastOK (P : List ℕ → ℕ → Bool) (prev : Tree) (k : ℕ) (l : List ℕ) : Bool :=
  (Nat.beq k 0 && !(allFinal l)) || thas prev l || !(P l k)

theorem lastOK_sound {m : Bool} {P : List ℕ → ℕ → Bool} {prev : Tree} {k : ℕ} {l : List ℕ}
    (hP : PruneOK m P) (hnd : l.Nodup)
    (hinv : Inv m prev k) (h : lastOK P prev k l = true) : ¬ Reach m l.toFinset k := by
  intro hR
  simp only [lastOK, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with (h | h) | h
  · have hk : k = 0 := Nat.eq_of_beq_eq_true h.1
    subst hk
    exact notFinal h.2 hR.zero
  · exact hinv l h hR
  · rw [hP l k hnd hR] at h; exact Bool.noConfusion h

/-- one successor: size test `sz`, cover test on the rectangle union `c`, then table lookup. -/
def sOK (P : List ℕ → ℕ → Bool) (prev : Tree) (k : ℕ) (l : List ℕ) (u v w : ℕ) (sz : Bool) (c : ℕ) (ka kb : Bool) : Bool :=
  sz || !(covR c) || lastOK P prev k (ins w (l.filter (remF ka kb u v)))

def blkAny (m : Bool) (w : ℕ) : List ℕ → Bool
  | [] => false
  | d :: l => blk m w d || blkAny m w l

theorem blkAny_false (m : Bool) (w : ℕ) : ∀ l : List ℕ, (∀ d ∈ l, blk m w d = false) →
    blkAny m w l = false := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    simp only [blkAny, h a List.mem_cons_self, Bool.false_or]
    exact ih (fun d hd => h d (List.mem_cons_of_mem _ hd))

def opOK2 (P : List ℕ → ℕ → Bool) (prev : Tree) (k : ℕ) (l : List ℕ) (u ru v rv w c : ℕ) : Bool :=
  sOK P prev k l u v w (Nat.blt (Nat.add k 2) l.length) c false false &&
  sOK P prev k l u v w (Nat.blt (Nat.succ k) l.length) (Nat.lor c rv) false true &&
  sOK P prev k l u v w (Nat.blt (Nat.succ k) l.length) (Nat.lor c ru) true false &&
  sOK P prev k l u v w (Nat.blt k l.length) (Nat.lor c (Nat.lor ru rv)) true true

def opOK (m : Bool) (P : List ℕ → ℕ → Bool) (prev : Tree) (k : ℕ) (l : List ℕ) (u ru v rv ro w : ℕ) : Bool :=
  blkAny m w base12 || blkAny m w l || opOK2 P prev k l u ru v rv w (Nat.lor (rectW w) ro)

/-- union of the rectangles of the words other than `u`, `v`. -/
def orEx (u v : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: l => cond (Nat.beq x u || Nat.beq x v) (orEx u v l) (Nat.lor (rectW x) (orEx u v l))

theorem orEx_tb (u v p : ℕ) : ∀ l : List ℕ, ∀ x : ℕ, x ∈ l → x ≠ u → x ≠ v →
    (rectW x).testBit p = true → (orEx u v l).testBit p = true := by
  intro l
  induction l with
  | nil => intro x hx; simp at hx
  | cons y l ih =>
    intro x hx hxu hxv h
    unfold orEx
    rcases List.mem_cons.mp hx with hxa | hx
    · subst hxa
      rw [(beq_false_iff x u).mpr hxu, (beq_false_iff x v).mpr hxv]
      show (rectW x ||| orEx u v l).testBit p = true
      rw [Nat.testBit_or, h]; rfl
    · have := ih x hx hxu hxv h
      cases (Nat.beq y u || Nat.beq y v)
      · show (rectW y ||| orEx u v l).testBit p = true
        rw [Nat.testBit_or, this]; simp
      · exact this

def pairOK (m : Bool) (P : List ℕ → ℕ → Bool) (prev : Tree) (k : ℕ) (l : List ℕ) (u v : ℕ) : Bool :=
  opOK m P prev k l u (rectW u) v (rectW v) (orEx u v l) (Nat.land u v) &&
  opOK m P prev k l u (rectW u) v (rectW v) (orEx u v l) (Nat.lor u v)

def allB {α : Type} (f : α → Bool) : List α → Bool
  | [] => true
  | a :: l => f a && allB f l

theorem allB_mem {α : Type} (f : α → Bool) : ∀ l : List α, allB f l = true →
    ∀ x ∈ l, f x = true := by
  intro l
  induction l with
  | nil => intro _ x hx; simp at hx
  | cons a l ih =>
    intro h x hx
    simp only [allB, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

def pairsAll {α : Type} (f : α → α → Bool) : List α → Bool
  | [] => true
  | a :: l => allB (f a) l && pairsAll f l

theorem pairsAll_mem {α : Type} (f : α → α → Bool) : ∀ l : List α, pairsAll f l = true →
    ∀ u ∈ l, ∀ v ∈ l, u ≠ v → f u v = true ∨ f v u = true := by
  intro l
  induction l with
  | nil => intro _ u hu; simp at hu
  | cons a l ih =>
    intro h u hu v hv huv
    simp only [pairsAll, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hu with hua | hu
    · rcases List.mem_cons.mp hv with hva | hv
      · exact absurd (hua.trans hva.symm) huv
      · rw [hua]; exact Or.inl (allB_mem _ l h.1 v hv)
    · rcases List.mem_cons.mp hv with hva | hv
      · rw [hva]; exact Or.inr (allB_mem _ l h.1 u hu)
      · exact ih h.2 u hu v hv huv

theorem size_lb (D : Finset ℕ) (u v : ℕ) (ka kb : Bool) :
    D.card ≤ (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))).card +
      (cond ka 0 1 + cond kb 0 1) := by
  have hsub : D ⊆ (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ∪
      ((cond ka ∅ {u}) ∪ (cond kb ∅ {v})) := by
    intro x hx
    by_cases h1 : x = u <;> by_cases h2 : x = v <;> cases ka <;> cases kb <;> simp_all
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))
    ((cond ka ∅ {u}) ∪ (cond kb ∅ {v}))
  have h3 := Finset.card_union_le (cond ka (∅ : Finset ℕ) {u}) (cond kb ∅ {v})
  have h4 : (cond ka (∅ : Finset ℕ) {u}).card = cond ka 0 1 := by cases ka <;> simp
  have h5 : (cond kb (∅ : Finset ℕ) {v}).card = cond kb 0 1 := by cases kb <;> simp
  omega

theorem pair_sound {m : Bool} {P : List ℕ → ℕ → Bool} {prev : Tree} {k : ℕ} {l : List ℕ} {u v : ℕ}
    (hP : PruneOK m P) (hinv : Inv m prev k) (hnd : l.Nodup) (hp : pairOK m P prev k l u v = true)
    (hu : u ∈ l) (hv : v ∈ l)
    (ka kb : Bool) (w : ℕ) (hw : w = u &&& v ∨ w = u ||| v)
    (hd : ∀ d ∈ l, blk m w d = false) (hb : ∀ d ∈ base12, blk m w d = false) :
    ¬ Reach m (insert w (l.toFinset.filter
      (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k := by
  intro hR
  simp only [pairOK, Bool.and_eq_true] at hp
  have hop : opOK m P prev k l u (rectW u) v (rectW v) (orEx u v l) w = true := by
    rcases hw with rfl | rfl
    · exact hp.1
    · exact hp.2
  simp only [opOK, blkAny_false m w base12 hb, blkAny_false m w l hd, Bool.false_or, opOK2,
    Bool.and_eq_true] at hop
  have hwl : w ∉ l := fun hm => by
    have := hd w hm
    rw [blk_refl] at this
    exact Bool.noConfusion this
  -- size
  have hsz : l.length ≤ k + (cond ka 0 1 + cond kb 0 1) := by
    have h1 := hR.card
    have hwF : w ∉ l.toFinset.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwl (List.mem_toFinset.mp (Finset.mem_of_mem_filter _ hm))
    rw [Finset.card_insert_of_notMem hwF] at h1
    have h2 := size_lb l.toFinset u v ka kb
    rw [List.toFinset_card_of_nodup hnd] at h2
    omega
  -- cover
  have hbit : ∀ p, p < 144 → ((rectW w).testBit p = true ∨ (orEx u v l).testBit p = true) ∨
      (ka = true ∧ (rectW u).testBit p = true) ∨ (kb = true ∧ (rectW v).testBit p = true) := by
    intro p hp
    obtain ⟨x, hx, hxb⟩ := sep_bit hR p hp
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inl (Or.inl hxb)
    · obtain ⟨hxl, h1, h2⟩ := Finset.mem_filter.mp hx
      by_cases hxu : x = u
      · exact Or.inr (Or.inl ⟨h1.resolve_right (fun h => h hxu), hxu ▸ hxb⟩)
      · by_cases hxv : x = v
        · exact Or.inr (Or.inr ⟨h2.resolve_right (fun h => h hxv), hxv ▸ hxb⟩)
        · exact Or.inl (Or.inr (orEx_tb u v p _ x (List.mem_toFinset.mp hxl) hxu hxv hxb))
  have hfs : (ins w (l.filter (remF ka kb u v))).toFinset =
      insert w (l.toFinset.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) := by
    ext x
    rw [List.mem_toFinset, (ins_perm w _).mem_iff]
    simp [remF, List.mem_filter, beq_false_iff]
  have key : ∀ (sz : Bool) (c : ℕ), sOK P prev k l u v w sz c ka kb = true →
      (sz = true → False) → (∀ p, p < 144 → c.testBit p = true) → False := by
    intro sz c h h1 h2
    simp only [sOK, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with (h | h) | h
    · exact h1 h
    · rw [covR_of c h2] at h; exact Bool.noConfusion h
    · rw [← hfs] at hR
      refine lastOK_sound hP ?_ hinv h hR
      rw [(ins_perm w _).nodup_iff]
      exact List.nodup_cons.mpr ⟨fun hm => hwl (List.mem_filter.mp hm).1, hnd.filter _⟩
  cases ka <;> cases kb
  · refine key _ _ hop.1.1.1 (fun h => ?_) (fun p hp => ?_)
    · have : k + 2 < l.length := by simpa [Nat.blt_eq] using h
      simp at hsz; omega
    · have := hbit p hp
      show (rectW w ||| orEx u v l).testBit p = true
      rw [Nat.testBit_or]; simp at this; simpa using this
  · refine key _ _ hop.1.1.2 (fun h => ?_) (fun p hp => ?_)
    · have : k + 1 < l.length := by simpa [Nat.blt_eq] using h
      simp at hsz; omega
    · have := hbit p hp
      show ((rectW w ||| orEx u v l) ||| rectW v).testBit p = true
      rw [Nat.testBit_or, Nat.testBit_or]; simp at this; simpa using this
  · refine key _ _ hop.1.2 (fun h => ?_) (fun p hp => ?_)
    · have : k + 1 < l.length := by simpa [Nat.blt_eq] using h
      simp at hsz; omega
    · have := hbit p hp
      show ((rectW w ||| orEx u v l) ||| rectW u).testBit p = true
      rw [Nat.testBit_or, Nat.testBit_or]; simp at this; simpa using this
  · refine key _ _ hop.2 (fun h => ?_) (fun p hp => ?_)
    · have : k < l.length := by simpa [Nat.blt_eq] using h
      simp at hsz; omega
    · have := hbit p hp
      show ((rectW w ||| orEx u v l) ||| (rectW u ||| rectW v)).testBit p = true
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or]; simp at this; simpa using this

def expOK (m : Bool) (P : List ℕ → ℕ → Bool) (prev : Tree) (k : ℕ) (l : List ℕ) : Bool :=
  sortedB l && !(allFinal l) && pairsAll (pairOK m P prev k l) l

theorem expOK_sound {m : Bool} {P : List ℕ → ℕ → Bool} {prev : Tree} {k : ℕ} {l : List ℕ}
    (hP : PruneOK m P) (hinv : Inv m prev k)
    (h : expOK m P prev k l = true) : ¬ Reach m l.toFinset (k + 1) := by
  intro hR
  simp only [expOK, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hs, hf⟩, hp⟩ := h
  have hnd := sortedB_nodup hs
  rcases hR.inv with he | ⟨u, v, w, ka, kb, hu, hv, hw, hd, hb, hR'⟩
  · exact notFinal hf he
  · have hd' : ∀ d ∈ l, blk m w d = false := fun d hdm => hd d (List.mem_toFinset.mpr hdm)
    have hu' := List.mem_toFinset.mp hu
    have hv' := List.mem_toFinset.mp hv
    have huv : u ≠ v := by
      rintro rfl
      have hwu : w = u := by
        rcases hw with hw | hw
        · rw [hw, Nat.and_self]
        · rw [hw, Nat.or_self]
      have := hd u hu
      rw [hwu, blk_refl] at this
      exact Bool.noConfusion this
    rcases pairsAll_mem _ _ hp u hu' v hv' huv with h1 | h1
    · exact pair_sound hP hinv hnd h1 hu' hv' ka kb w hw hd' hb hR'
    · have hw2 : w = v &&& u ∨ w = v ||| u := by
        rw [Nat.and_comm v u, Nat.or_comm v u]; exact hw
      have hfe : (l.toFinset.filter (fun x => (kb = true ∨ x ≠ v) ∧ (ka = true ∨ x ≠ u))) =
          (l.toFinset.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) := by
        ext x
        simp only [Finset.mem_filter]
        tauto
      have := pair_sound hP hinv hnd h1 hv' hu' kb ka w hw2 hd' hb
      rw [hfe] at this
      exact this hR'

/-- all sublists of a list satisfy `p`. -/
def subsAll : List ℕ → (List ℕ → Bool) → Bool
  | [], p => p []
  | a :: l, p => subsAll l p && subsAll l (fun s => p (a :: s))

theorem subsAll_sub : ∀ (l : List ℕ) (p : List ℕ → Bool), subsAll l p = true →
    ∀ s : List ℕ, s.Sublist l → p s = true := by
  intro l
  induction l with
  | nil =>
    intro p h s hs
    rw [List.sublist_nil.mp hs]; exact h
  | cons a l ih =>
    intro p h s hs
    simp only [subsAll, Bool.and_eq_true] at h
    cases hs with
    | cons _ hs' => exact ih p h.1 s hs'
    | cons_cons _ hs' => exact ih _ h.2 _ hs'

-- kernel-friendly versions: raw recursors, fully unfolded into one term

def bor (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) b true a
def band (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) false b a
def bnot (a : Bool) : Bool := @Bool.rec (fun _ => Bool) true false a

theorem bor_eq (a b : Bool) : bor a b = (a || b) := by cases a <;> rfl
theorem band_eq (a b : Bool) : band a b = (a && b) := by cases a <;> rfl
theorem bnot_eq (a : Bool) : bnot a = !a := by cases a <;> rfl

def domN' (w d : ℕ) : Bool :=
  band (Nat.beq (Nat.land (Nat.land w 4095) (Nat.sub 16777215 d)) 0)
    (Nat.beq (Nat.land (Nat.land d (Nat.sub 16777215 w)) 16773120) 0)

theorem domN'_eq (w d : ℕ) : domN' w d = domN w d := by
  unfold domN' domN; rw [band_eq]

def blk' (m : Bool) (w d : ℕ) : Bool := @Bool.rec (fun _ => Bool) (Nat.beq w d) (domN' w d) m

theorem blk'_eq (m : Bool) (w d : ℕ) : blk' m w d = blk m w d := by
  cases m
  · rfl
  · show domN' w d = domN w d
    exact domN'_eq w d

def blkAny' (m : Bool) (w : ℕ) (l : List ℕ) : Bool :=
  @List.rec ℕ (fun _ => Bool) false (fun d _ ih => bor (blk' m w d) ih) l

theorem blkAny'_eq (m : Bool) (w : ℕ) (l : List ℕ) : blkAny' m w l = blkAny m w l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    show bor (blk' m w d) (blkAny' m w l) = (blk m w d || blkAny m w l)
    rw [ih, bor_eq, blk'_eq]

def tb' (w e : ℕ) : Bool := bnot (Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb'_eq (w e : ℕ) : tb' w e = tb w e := by
  unfold tb' tb; rw [bnot_eq]

def rect' (x J n : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ) 0
    (fun e ih => Nat.lor (@Bool.rec (fun _ => ℕ) 0 (Nat.shiftLeft J (Nat.mul 12 e)) (tb' x e)) ih) n

theorem rect'_eq (x J n : ℕ) : rect' x J n = rect x J n := by
  induction n with
  | zero => rfl
  | succ e ih =>
    show Nat.lor (@Bool.rec (fun _ => ℕ) 0 (Nat.shiftLeft J (Nat.mul 12 e)) (tb' x e)) (rect' x J e) =
      Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)
    rw [ih, tb'_eq]
    cases tb x e <;> rfl

def rectW' (x : ℕ) : ℕ := rect' x (Nat.xor (Nat.shiftRight x 12) 4095) 12

theorem rectW'_eq (x : ℕ) : rectW' x = rectW x := rect'_eq _ _ _

def orEx' (u v : ℕ) (l : List ℕ) : ℕ :=
  @List.rec ℕ (fun _ => ℕ) 0
    (fun x _ ih => @Bool.rec (fun _ => ℕ) (Nat.lor (rectW' x) ih) ih
      (bor (Nat.beq x u) (Nat.beq x v))) l

theorem orEx'_eq (u v : ℕ) (l : List ℕ) : orEx' u v l = orEx u v l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show @Bool.rec (fun _ => ℕ) (Nat.lor (rectW' x) (orEx' u v l)) (orEx' u v l)
      (bor (Nat.beq x u) (Nat.beq x v)) =
      cond (Nat.beq x u || Nat.beq x v) (orEx u v l) (Nat.lor (rectW x) (orEx u v l))
    rw [ih, bor_eq, rectW'_eq]
    cases (Nat.beq x u || Nat.beq x v) <;> rfl

def allFinal' (l : List ℕ) : Bool :=
  @List.rec ℕ (fun _ => Bool) true (fun a _ ih => band (Nat.beq a 4095) ih) l

theorem allFinal'_eq (l : List ℕ) : allFinal' l = allFinal l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show band (Nat.beq a 4095) (allFinal' l) = (Nat.beq a 4095 && allFinal l)
    rw [ih, band_eq]

def ins' (w : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [w]
    (fun a t ih => @Bool.rec (fun _ => List ℕ) (a :: ih) (w :: a :: t) (Nat.blt w a)) l

theorem ins'_eq (w : ℕ) (l : List ℕ) : ins' w l = ins w l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show @Bool.rec (fun _ => List ℕ) (a :: ins' w l) (w :: a :: l) (Nat.blt w a) =
      cond (Nat.blt w a) (w :: a :: l) (a :: ins w l)
    rw [ih]
    cases Nat.blt w a <;> rfl

def filt' (ka kb : Bool) (u v : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) []
    (fun x _ ih => @Bool.rec (fun _ => List ℕ) ih (x :: ih)
      (band (bor ka (bnot (Nat.beq x u))) (bor kb (bnot (Nat.beq x v))))) l

theorem filt'_eq (ka kb : Bool) (u v : ℕ) (l : List ℕ) :
    filt' ka kb u v l = l.filter (remF ka kb u v) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show @Bool.rec (fun _ => List ℕ) (filt' ka kb u v l) (x :: filt' ka kb u v l)
      (band (bor ka (bnot (Nat.beq x u))) (bor kb (bnot (Nat.beq x v)))) = _
    rw [ih, band_eq, bor_eq, bor_eq, bnot_eq, bnot_eq, List.filter_cons]
    show _ = if remF ka kb u v x = true then _ else _
    unfold remF
    cases ((ka || !Nat.beq x u) && (kb || !Nat.beq x v)) <;> rfl

def lcmp' (x y : List ℕ) : Ordering :=
  @List.rec ℕ (fun _ => List ℕ → Ordering)
    (fun y => @List.rec ℕ (fun _ => Ordering) Ordering.eq (fun _ _ _ => Ordering.lt) y)
    (fun a _ ih y => @List.rec ℕ (fun _ => Ordering) Ordering.gt
      (fun b y' _ => @Bool.rec (fun _ => Ordering)
        (@Bool.rec (fun _ => Ordering) (ih y') Ordering.gt (Nat.blt b a)) Ordering.lt (Nat.blt a b)) y)
    x y

theorem lcmp'_eq (x : List ℕ) : ∀ y : List ℕ, lcmp' x y = lcmp x y := by
  induction x with
  | nil => intro y; cases y <;> rfl
  | cons a x ih =>
    intro y
    cases y with
    | nil => rfl
    | cons b y =>
      show @Bool.rec (fun _ => Ordering)
        (@Bool.rec (fun _ => Ordering) (lcmp' x y) Ordering.gt (Nat.blt b a)) Ordering.lt (Nat.blt a b) =
        cond (Nat.blt a b) Ordering.lt (cond (Nat.blt b a) Ordering.gt (lcmp x y))
      rw [ih y]
      cases Nat.blt a b <;> cases Nat.blt b a <;> rfl

noncomputable def has' (t : Tree) (x : List ℕ) : Bool :=
  @BinaryTree.rec (List ℕ) (fun _ => Bool) false
    (fun key _ _ ihl ihr => @Ordering.rec (fun _ => Bool) ihl true ihr (lcmp' x key)) t

theorem has'_eq (t : Tree) (x : List ℕ) : has' t x = thas t x := by
  induction t with
  | nil => rfl
  | node key l r ihl ihr =>
    show @Ordering.rec (fun _ => Bool) (has' l x) true (has' r x) (lcmp' x key) =
      thas (BinaryTree.node key l r) x
    rw [ihl, ihr, lcmp'_eq]
    cases h : lcmp x key <;> rw [thas, h]

noncomputable def lastOK' (P : List ℕ → ℕ → Bool) (prev : Tree) (k : ℕ) (l : List ℕ) : Bool :=
  bor (bor (band (Nat.beq k 0) (bnot (allFinal' l))) (has' prev l)) (bnot (P l k))

theorem lastOK'_eq (P : List ℕ → ℕ → Bool) (prev : Tree) (k : ℕ) (l : List ℕ) : lastOK' P prev k l = lastOK P prev k l := by
  unfold lastOK' lastOK
  rw [bor_eq, bor_eq, band_eq, bnot_eq, bnot_eq, allFinal'_eq, has'_eq]

def covR' (c : ℕ) : Bool := Nat.beq (Nat.land c full) full

/-- hand `f` the value of `x` as an evaluated numeral (the kernel substitutes arguments
unevaluated; a recursor on the argument forces it). -/
def forceN (x : ℕ) (f : ℕ → Bool) : Bool :=
  @Nat.rec (fun _ => Bool) (f 0) (fun p _ => f (Nat.succ p)) x

theorem forceN_eq (x : ℕ) (f : ℕ → Bool) : forceN x f = f x := by
  cases x <;> rfl

/-- hand `c` the list `l` with evaluated spine and elements. -/
def forceL (l : List ℕ) (c : List ℕ → Bool) : Bool :=
  @List.rec ℕ (fun _ => (List ℕ → Bool) → Bool) (fun c => c [])
    (fun x _ ih c => forceN x (fun x' => ih (fun t => c (x' :: t)))) l c

theorem forceL_eq (l : List ℕ) : ∀ c : List ℕ → Bool, forceL l c = c l := by
  induction l with
  | nil => intro c; rfl
  | cons x l ih =>
    intro c
    show forceN x (fun x' => forceL l (fun t => c (x' :: t))) = c (x :: l)
    rw [forceN_eq, ih]

noncomputable def sOK' (P : List ℕ → ℕ → Bool) (prev : Tree) (k : ℕ) (l : List ℕ) (u v w : ℕ) (sz : Bool) (c : ℕ) (ka kb : Bool) : Bool :=
  bor (bor sz (bnot (covR' c))) (forceL (ins' w (filt' ka kb u v l)) (lastOK' P prev k))

theorem sOK'_eq (P : List ℕ → ℕ → Bool) (prev : Tree) (k : ℕ) (l : List ℕ) (u v w : ℕ) (sz : Bool) (c : ℕ) (ka kb : Bool) :
    sOK' P prev k l u v w sz c ka kb = sOK P prev k l u v w sz c ka kb := by
  unfold sOK' sOK
  rw [bor_eq, bor_eq, bnot_eq, forceL_eq, lastOK'_eq, ins'_eq, filt'_eq]
  rfl

def len' (l : List ℕ) : ℕ := @List.rec ℕ (fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) l

theorem len'_eq (l : List ℕ) : len' l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => show Nat.succ (len' l) = _; rw [ih]; rfl

noncomputable def opOK2' (P : List ℕ → ℕ → Bool) (prev : Tree) (k : ℕ) (l : List ℕ) (u ru v rv w c : ℕ) : Bool :=
  band (band (band
    (sOK' P prev k l u v w (Nat.blt (Nat.add k 2) (len' l)) c false false)
    (sOK' P prev k l u v w (Nat.blt (Nat.succ k) (len' l)) (Nat.lor c rv) false true))
    (sOK' P prev k l u v w (Nat.blt (Nat.succ k) (len' l)) (Nat.lor c ru) true false))
    (sOK' P prev k l u v w (Nat.blt k (len' l)) (Nat.lor c (Nat.lor ru rv)) true true)

theorem opOK2'_eq (P : List ℕ → ℕ → Bool) (prev : Tree) (k : ℕ) (l : List ℕ) (u ru v rv w c : ℕ) :
    opOK2' P prev k l u ru v rv w c = opOK2 P prev k l u ru v rv w c := by
  unfold opOK2' opOK2
  simp only [band_eq, sOK'_eq, len'_eq]

noncomputable def opOK' (m : Bool) (P : List ℕ → ℕ → Bool) (prev : Tree) (k : ℕ) (l : List ℕ) (u ru v rv ro w : ℕ) : Bool :=
  bor (bor (blkAny' m w base12) (blkAny' m w l))
    (opOK2' P prev k l u ru v rv w (Nat.lor (rectW' w) ro))

theorem opOK'_eq (m : Bool) (P : List ℕ → ℕ → Bool) (prev : Tree) (k : ℕ) (l : List ℕ) (u ru v rv ro w : ℕ) :
    opOK' m P prev k l u ru v rv ro w = opOK m P prev k l u ru v rv ro w := by
  unfold opOK' opOK
  simp only [bor_eq, blkAny'_eq, opOK2'_eq, rectW'_eq]

noncomputable def pairOK' (m : Bool) (P : List ℕ → ℕ → Bool) (prev : Tree) (k : ℕ) (l : List ℕ) (u v : ℕ) : Bool :=
  band (opOK' m P prev k l u (rectW' u) v (rectW' v) (orEx' u v l) (Nat.land u v))
    (opOK' m P prev k l u (rectW' u) v (rectW' v) (orEx' u v l) (Nat.lor u v))

theorem pairOK'_eq (m : Bool) (P : List ℕ → ℕ → Bool) (prev : Tree) (k : ℕ) (l : List ℕ) (u v : ℕ) :
    pairOK' m P prev k l u v = pairOK m P prev k l u v := by
  unfold pairOK' pairOK
  simp only [band_eq, opOK'_eq, rectW'_eq, orEx'_eq]

def allB' (f : ℕ → Bool) (l : List ℕ) : Bool :=
  @List.rec ℕ (fun _ => Bool) true (fun a _ ih => band (f a) ih) l

theorem allB'_eq (f : ℕ → Bool) (l : List ℕ) : allB' f l = allB f l := by
  induction l with
  | nil => rfl
  | cons a l ih => show band (f a) (allB' f l) = (f a && allB f l); rw [ih, band_eq]

def pairsAll' (f : ℕ → ℕ → Bool) (l : List ℕ) : Bool :=
  @List.rec ℕ (fun _ => Bool) true (fun a t ih => band (allB' (f a) t) ih) l

theorem pairsAll'_eq (f : ℕ → ℕ → Bool) (l : List ℕ) : pairsAll' f l = pairsAll f l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show band (allB' (f a) l) (pairsAll' f l) = (allB (f a) l && pairsAll f l)
    rw [ih, band_eq, allB'_eq]

noncomputable def expOK' (m : Bool) (P : List ℕ → ℕ → Bool) (prev : Tree) (k : ℕ) (l : List ℕ) : Bool :=
  band (band (sortedB l) (bnot (allFinal' l))) (pairsAll' (pairOK' m P prev k l) l)

theorem expOK'_eq (m : Bool) (P : List ℕ → ℕ → Bool) (prev : Tree) (k : ℕ) (l : List ℕ) :
    expOK' m P prev k l = expOK m P prev k l := by
  unfold expOK' expOK
  have : pairOK' m P prev k l = pairOK m P prev k l := by
    funext u v; exact pairOK'_eq m P prev k l u v
  rw [band_eq, band_eq, bnot_eq, allFinal'_eq, pairsAll'_eq, this]

/-- `expOK'` with every auxiliary definition unfolded (one closed term for the kernel). -/
noncomputable def expFastSub :
    {f : Bool → (List ℕ → ℕ → Bool) → Tree → ℕ → List ℕ → Bool // f = expOK'} := by
  refine ⟨?f, ?h⟩
  case h =>
    delta expOK' pairsAll' allB' pairOK' opOK' opOK2' sOK' len' covR' lastOK' has' lcmp' filt' ins'
      allFinal' orEx' rectW' rect' tb' blkAny' blk' domN' band bor bnot full base12 base10 forceL forceN
    beta_reduce
    exact rfl

noncomputable def expFast : Bool → (List ℕ → ℕ → Bool) → Tree → ℕ → List ℕ → Bool :=
  expFastSub.1

theorem expFast_eq (m : Bool) (P : List ℕ → ℕ → Bool) (prev : Tree) (k : ℕ) :
    expFast m P prev k = expOK m P prev k := by
  funext l
  have : expFast = expOK' := expFastSub.2
  rw [this]
  exact expOK'_eq m P prev k l

theorem level_fast {m : Bool} {P : List ℕ → ℕ → Bool} {prev T : Tree} {k : ℕ}
    (hP : PruneOK m P) (hinv : Inv m prev k)
    (h : tall (expFast m P prev k) T = true) : Inv m T (k + 1) := by
  rw [expFast_eq] at h
  intro x hx
  exact expOK_sound hP hinv (thas_all _ T x h hx)

theorem tall_node (p : List ℕ → Bool) (l r : Tree) (key : List ℕ) (h1 : tall p l = true)
    (h2 : p key = true) (h3 : tall p r = true) : tall p (BinaryTree.node key l r) = true := by
  simp only [tall, h1, h2, h3]; rfl

theorem inv_leaf (m : Bool) : Inv m BinaryTree.nil 0 := by
  intro x hx
  simp [thas] at hx

/-- the conclusion of a certificate: no subset of the base words reaches the target. -/
def NoStart (m : Bool) (n : ℕ) : Prop :=
  ∀ L : Finset ℕ, (∀ x ∈ L, x ∈ base10) → ¬ Reach m L n

theorem start_sound {m : Bool} {prev : Tree} {n : ℕ} (hinv : Inv m prev n)
    (h : subsAll base10 (closed prev n) = true) : NoStart m n := by
  intro L hL
  have hs : (base10.filter (fun x => decide (x ∈ L))).Sublist base10 := List.filter_sublist
  have he : (base10.filter (fun x => decide (x ∈ L))).toFinset = L := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hL x h, h⟩⟩
  have hnd : (base10.filter (fun x => decide (x ∈ L))).Nodup := List.Nodup.sublist hs (by decide)
  have := closed_sound hnd hinv (subsAll_sub base10 _ h _ hs)
  rw [he] at this
  exact this

/-- reachability with history: `H` = all words produced so far (live or not); a new word must
not be blocked by `base12`, by `H`, or by the live set `D`. -/
inductive ReachH (m : Bool) : Finset ℕ → Finset ℕ → ℕ → Prop
  | done (H : Finset ℕ) (k : ℕ) : ReachH m H {4095} k
  | step (H D : Finset ℕ) (k u v w : ℕ) (ka kb : Bool) :
      u ∈ D → v ∈ D → (w = u &&& v ∨ w = u ||| v) →
      (∀ d ∈ H, blk m w d = false) →
      (∀ d ∈ D, blk m w d = false) → (∀ d ∈ base12, blk m w d = false) →
      ReachH m (insert w H)
        (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k →
      ReachH m H D (k + 1)

theorem ReachH.toReach {m : Bool} {H D : Finset ℕ} {k : ℕ} (h : ReachH m H D k) : Reach m D k := by
  induction h with
  | done H k => exact Reach.done k
  | step H D k u v w ka kb hu hv hw _ hd hb _ ih => exact Reach.step D k u v w ka kb hu hv hw hd hb ih

theorem ReachH.anti {m : Bool} {H D : Finset ℕ} {k : ℕ} (h : ReachH m H D k) :
    ∀ H' : Finset ℕ, H' ⊆ H → ReachH m H' D k := by
  induction h with
  | done H k => intro H' _; exact ReachH.done H' k
  | step H D k u v w ka kb hu hv hw hH hd hb _ ih =>
    intro H' hsub
    exact ReachH.step H' D k u v w ka kb hu hv hw (fun d hd' => hH d (hsub hd')) hd hb
      (ih _ (Finset.insert_subset_insert w hsub))

theorem ReachH.mono {m : Bool} {H D : Finset ℕ} {k : ℕ} (h : ReachH m H D k) :
    ReachH m H D (k + 1) := by
  induction h with
  | done H k => exact ReachH.done _ _
  | step H D k u v w ka kb hu hv hw hH hd hb _ ih =>
    exact ReachH.step H D (k + 1) u v w ka kb hu hv hw hH hd hb ih

theorem ReachH.mono_le {m : Bool} {H D : Finset ℕ} {k k' : ℕ} (hk : k ≤ k') (h : ReachH m H D k) :
    ReachH m H D k' := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ih.mono

theorem ReachH.inv' {m : Bool} {H D : Finset ℕ} {k' : ℕ} (h : ReachH m H D k') : ∀ k : ℕ,
    k' = k + 1 →
    D = {4095} ∨ ∃ (u v w : ℕ) (ka kb : Bool), u ∈ D ∧ v ∈ D ∧ (w = u &&& v ∨ w = u ||| v) ∧
      (∀ d ∈ H, blk m w d = false) ∧
      (∀ d ∈ D, blk m w d = false) ∧ (∀ d ∈ base12, blk m w d = false) ∧
      ReachH m (insert w H)
        (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k := by
  induction h with
  | done H k0 => intro _ _; exact Or.inl rfl
  | step H D k0 u v w ka kb hu hv hw hH hd hb hr _ =>
    intro k hk
    obtain rfl : k0 = k := by omega
    exact Or.inr ⟨u, v, w, ka, kb, hu, hv, hw, hH, hd, hb, hr⟩

-- from a trace to `Reach`

inductive Tr (m : Bool) : List ℕ → Prop
  | nil : Tr m []
  | snoc (s : List ℕ) (w : ℕ) : Tr m s → w < 16777216 →
      (∀ d ∈ base12 ++ s, blk m w d = false) →
      (∃ u ∈ base12 ++ s, ∃ v ∈ base12 ++ s, w = u &&& v ∨ w = u ||| v) → Tr m (s ++ [w])

theorem Tr.bound {m : Bool} {s : List ℕ} (h : Tr m s) : ∀ x ∈ s, x < 16777216 := by
  induction h with
  | nil => intro x hx; simp at hx
  | snoc s w _ hw _ _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih x hx
    · rw [List.mem_singleton.mp hx]; exact hw

theorem ones_and (v : ℕ) (hv : v < 16777216) : 16777215 &&& v = v := by
  have e : (16777215 : ℕ) = 2 ^ 24 - 1 := by norm_num
  rw [Nat.and_comm, e, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt hv

theorem ones_or (v : ℕ) (hv : v < 16777216) : 16777215 ||| v = 16777215 := by
  have e : (16777215 : ℕ) = 2 ^ 24 - 1 := by norm_num
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, e, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 24
  · simp [hi]
  · have : v.testBit i = false := by
      apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le hv (by
        have : (2 : ℕ) ^ 24 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega)
    simp [hi, this]

theorem absorb (S : List ℕ) (h0 : 0 ∈ S) (h1 : 16777215 ∈ S) (hb : ∀ x ∈ S, x < 16777216)
    (u v : ℕ) (hu : u ∈ S) (hv : v ∈ S) (hz : u = 0 ∨ u = 16777215 ∨ u = v) :
    u &&& v ∈ S ∧ u ||| v ∈ S := by
  rcases hz with rfl | rfl | rfl
  · simpa using ⟨h0, hv⟩
  · rw [ones_and v (hb v hv), ones_or v (hb v hv)]; exact ⟨hv, h1⟩
  · simpa using hu

theorem base12_lt : ∀ x ∈ base12, x < 16777216 := by decide

theorem mem12 {x : ℕ} (h : x ∈ base12) : x = 0 ∨ x = 16777215 ∨ x ∈ base10 := by
  simpa [base12] using h

theorem Tr.reach {m : Bool} {s : List ℕ} (h : Tr m s) : ∀ (L : Finset ℕ) (k : ℕ),
    (∀ x ∈ L, x ∈ base10 ∨ x ∈ s) → ReachH m s.toFinset L k →
    ∃ L0 : Finset ℕ, (∀ x ∈ L0, x ∈ base10) ∧ ReachH m ∅ L0 (k + s.length) := by
  induction h with
  | nil =>
    intro L k hL hR
    exact ⟨L, fun x hx => (hL x hx).resolve_right (by simp), by simpa using hR⟩
  | snoc s w hs hwlt hdom hop ih =>
    intro L k hL hR
    have hlen : k + (s ++ [w]).length = k + s.length + 1 := by simp; omega
    rw [hlen]
    by_cases hwL : w ∈ L
    · obtain ⟨u, hu, v, hv, hw⟩ := hop
      have hne : ∀ x ∈ base12 ++ s, w ≠ x := fun x hx he => by
        have := hdom x hx
        rw [← he, blk_refl] at this
        exact Bool.noConfusion this
      have hbd : ∀ x ∈ base12 ++ s, x < 16777216 := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact base12_lt x hx
        · exact hs.bound x hx
      have h0 : (0 : ℕ) ∈ base12 ++ s := List.mem_append_left _ (by simp [base12])
      have h1 : (16777215 : ℕ) ∈ base12 ++ s := List.mem_append_left _ (by simp [base12])
      have hwS : ¬ (w ∈ base12 ++ s) := fun hm => hne w hm rfl
      have hu0 : ¬ (u = 0 ∨ u = 16777215 ∨ u = v) := fun hz => by
        have := absorb _ h0 h1 hbd u v hu hv hz
        rcases hw with hw | hw
        · exact hwS (hw ▸ this.1)
        · exact hwS (hw ▸ this.2)
      have hv0 : ¬ (v = 0 ∨ v = 16777215) := fun hz => by
        have := absorb _ h0 h1 hbd v u hv hu (by tauto)
        rw [Nat.and_comm, Nat.or_comm] at this
        rcases hw with hw | hw
        · exact hwS (hw ▸ this.1)
        · exact hwS (hw ▸ this.2)
      have hu' : u ∈ base10 ∨ u ∈ s := by
        rcases List.mem_append.mp hu with hx | hx
        · rcases mem12 hx with h | h | h
          · exact absurd (Or.inl h) hu0
          · exact absurd (Or.inr (Or.inl h)) hu0
          · exact Or.inl h
        · exact Or.inr hx
      have hv' : v ∈ base10 ∨ v ∈ s := by
        rcases List.mem_append.mp hv with hx | hx
        · rcases mem12 hx with h | h | h
          · exact absurd (Or.inl h) hv0
          · exact absurd (Or.inr h) hv0
          · exact Or.inl h
        · exact Or.inr hx
      have hwu : w ≠ u := hne u hu
      have hwv : w ≠ v := hne v hv
      have hL' : ∀ x ∈ insert u (insert v (L.erase w)), x ∈ base10 ∨ x ∈ s := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hu'
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hv'
        have hx2 := Finset.mem_erase.mp hx
        rcases hL x hx2.2 with h | h
        · exact Or.inl h
        · rcases List.mem_append.mp h with h | h
          · exact Or.inr h
          · exact absurd (List.mem_singleton.mp h) hx2.1
      have hsub : ∀ x, (x ∈ base10 ∨ x ∈ s) → x ∈ base12 ++ s := by
        intro x hx
        rcases hx with h | h
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        · exact List.mem_append_right _ h
      have hEq : insert w ((insert u (insert v (L.erase w))).filter
          (fun x => (decide (u ∈ L) = true ∨ x ≠ u) ∧ (decide (v ∈ L) = true ∨ x ≠ v))) = L := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase, decide_eq_true_eq]
        constructor
        · rintro (rfl | ⟨hx, h1, h2⟩)
          · exact hwL
          · rcases hx with rfl | rfl | hx
            · exact h1.resolve_right (fun h => h rfl)
            · exact h2.resolve_right (fun h => h rfl)
            · exact hx.2
        · intro hx
          by_cases hxw : x = w
          · exact Or.inl hxw
          · refine Or.inr ⟨Or.inr (Or.inr ⟨hxw, hx⟩), ?_, ?_⟩
            · by_cases hxu : x = u
              · exact Or.inl (hxu ▸ hx)
              · exact Or.inr hxu
            · by_cases hxv : x = v
              · exact Or.inl (hxv ▸ hx)
              · exact Or.inr hxv
      have hT : (s ++ [w]).toFinset = insert w s.toFinset := by
        ext x; simp [or_comm]
      have hR' : ReachH m s.toFinset (insert u (insert v (L.erase w))) (k + 1) := by
        refine ReachH.step _ _ k u v w (decide (u ∈ L)) (decide (v ∈ L)) (by simp) (by simp) hw
          (fun d hd => hdom d (List.mem_append_right _ (List.mem_toFinset.mp hd)))
          (fun d hd => hdom d (hsub d (hL' d hd)))
          (fun d hd => hdom d (List.mem_append_left _ hd)) ?_
        rw [hEq, ← hT]; exact hR
      obtain ⟨L0, hL0, hR0⟩ := ih _ (k + 1) hL' hR'
      refine ⟨L0, hL0, ?_⟩
      have e : k + 1 + s.length = k + s.length + 1 := by omega
      rw [← e]; exact hR0
    · have hL' : ∀ x ∈ L, x ∈ base10 ∨ x ∈ s := by
        intro x hx
        rcases hL x hx with h | h
        · exact Or.inl h
        · rcases List.mem_append.mp h with h | h
          · exact Or.inr h
          · exact absurd (List.mem_singleton.mp h ▸ hx) hwL
      obtain ⟨L0, hL0, hR0⟩ := ih L k hL' (hR.anti _ (by
        intro x hx
        rw [List.mem_toFinset] at hx ⊢
        exact List.mem_append_left _ hx))
      exact ⟨L0, hL0, hR0.mono⟩

/-- conclusion of a certificate with history. -/
def NoStartH (m : Bool) (n : ℕ) : Prop :=
  ∀ L : Finset ℕ, (∀ x ∈ L, x ∈ base10) → ¬ ReachH m ∅ L n

theorem NoStart.toH {m : Bool} {n : ℕ} (h : NoStart m n) : NoStartH m n :=
  fun L hL hR => h L hL hR.toReach

/-- Nat-level conclusion: no trace of length at most `n` contains 4095. -/
theorem no_trace {m : Bool} {n : ℕ} (h : NoStartH m n) {s : List ℕ}
    (hs : Tr m s) (hlen : s.length ≤ n) : 4095 ∉ s := by
  intro hmem
  obtain ⟨L0, hL0, hR0⟩ := hs.reach {4095} 0
    (fun x hx => Or.inr (Finset.mem_singleton.mp hx ▸ hmem)) (ReachH.done _ 0)
  exact h L0 hL0 (hR0.mono_le (by omega))

-- bridge to `BitVec 24`

def sD (rec : ℕ → List ℕ → Bool) (k : ℕ) (l : List ℕ) (u v w : ℕ) (sz : Bool) (c : ℕ)
    (ka kb : Bool) : Bool :=
  sz || !(covR c) || rec k (w :: l.filter (remF ka kb u v))

def opD2 (rec : ℕ → List ℕ → Bool) (k : ℕ) (l : List ℕ) (u ru v rv w c : ℕ) : Bool :=
  sD rec k l u v w (Nat.blt (Nat.add k 2) l.length) c false false &&
  sD rec k l u v w (Nat.blt (Nat.succ k) l.length) (Nat.lor c rv) false true &&
  sD rec k l u v w (Nat.blt (Nat.succ k) l.length) (Nat.lor c ru) true false &&
  sD rec k l u v w (Nat.blt k l.length) (Nat.lor c (Nat.lor ru rv)) true true

def opD (m : Bool) (rec : ℕ → List ℕ → Bool) (k : ℕ) (l : List ℕ) (u ru v rv ro w : ℕ) : Bool :=
  blkAny m w base12 || blkAny m w l || opD2 rec k l u ru v rv w (Nat.lor (rectW w) ro)

def pairD (m : Bool) (rec : ℕ → List ℕ → Bool) (k : ℕ) (l : List ℕ) (u v : ℕ) : Bool :=
  opD m rec k l u (rectW u) v (rectW v) (orEx u v l) (Nat.land u v) &&
  opD m rec k l u (rectW u) v (rectW v) (orEx u v l) (Nat.lor u v)

/-- one node: pruned, or (not final and every move is blocked or leads to a closed child). -/
def node (m : Bool) (P : List ℕ → ℕ → Bool) (rec : ℕ → List ℕ → Bool) (k : ℕ) (l : List ℕ) : Bool :=
  !(P l k) || (!(allFinal l) && (Nat.beq k 0 || pairsAll (pairD m rec (Nat.pred k) l) l))

theorem ite_p {c : Prop} [Decidable c] (a b : ℕ) (h : c) : (if c then a else b) = a := by
  split
  · rfl
  · contradiction

theorem ite_n {c : Prop} [Decidable c] (a b : ℕ) (h : ¬ c) : (if c then a else b) = b := by
  split
  · contradiction
  · rfl

theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab

/-- one backward step of the Karchmer-Wigderson partition: the cells owned by the gate `w` are
handed to its two inputs `u`, `v` according to `c`. -/
theorem kw_step (D D' : Finset ℕ) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, e < 12 → 12 ≤ i →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', e < 12 → e' < 12 → 12 ≤ i → 12 ≤ i' → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, e < 12 → 12 ≤ i →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', e < 12 → e' < 12 → 12 ≤ i → 12 ≤ i' → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, e < 12 → 12 ≤ i → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_p _ _ (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_n _ _ (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_p _ _ (h3), ite_p _ _ (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_n _ _ (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_n _ _ (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_n _ _ h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_n _ _ h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_n _ _ (h3n)]
        exact h3

theorem size_lb2 (D : Finset ℕ) (u v : ℕ) (ka kb : Bool) :
    D.card ≤ (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))).card +
      (cond ka 0 1 + cond kb 0 1) := by
  have hsub : D ⊆ (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ∪
      ((cond ka ∅ {u}) ∪ (cond kb ∅ {v})) := by
    intro x hx
    by_cases h1 : x = u <;> by_cases h2 : x = v <;> cases ka <;> cases kb <;> simp_all
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))
    ((cond ka ∅ {u}) ∪ (cond kb ∅ {v}))
  have h3 := Finset.card_union_le (cond ka (∅ : Finset ℕ) {u}) (cond kb ∅ {v})
  have h4 : (cond ka (∅ : Finset ℕ) {u}).card = cond ka 0 1 := by cases ka <;> simp
  have h5 : (cond kb (∅ : Finset ℕ) {v}).card = cond kb 0 1 := by cases kb <;> simp
  omega

theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

/-- **Karchmer-Wigderson partition.**  In a tight state (`|D| = k + 1`: every live word is read
exactly once, the rest of the computation is a read-once formula over `D`) every grid cell
(edge row `e < 12`, independent row `i ≥ 12`) has an owner `f e i ∈ D` with `e ∈ E(owner)`,
`i ∉ I(owner)`, and the cells of one owner form a combinatorial rectangle. -/
theorem Reach.kw {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) (ht : D.card = k + 1) :
    ∃ f : ℕ → ℕ → ℕ,
      (∀ e i, e < 12 → 12 ≤ i →
        f e i ∈ D ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
      (∀ e i e' i', e < 12 → e' < 12 → 12 ≤ i → 12 ≤ i' → f e i = f e' i' → f e i' = f e i) := by
  induction h with
  | done k =>
    refine ⟨fun _ _ => 4095, ?_, ?_⟩
    · intro e i he hi
      refine ⟨by simp, ?_, ?_⟩
      · rw [tb4095]; simpa using he
      · rw [tb4095]; simpa using hi
    · intros; rfl
  | step D k u v w ka kb hu hv hw hd hb hR ih =>
    have hwD : w ∉ D := fun hm => by
      have := hd w hm
      rw [blk_refl] at this
      exact Bool.noConfusion this
    have hwu : w ≠ u := fun h => hwD (h ▸ hu)
    have hwv : w ≠ v := fun h => hwD (h ▸ hv)
    have huv : u ≠ v := by
      rintro rfl
      rcases hw with hw | hw
      · rw [Nat.and_self] at hw; exact hwu hw
      · rw [Nat.or_self] at hw; exact hwu hw
    have hwF : w ∉ D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwD (Finset.mem_of_mem_filter _ hm)
    have hkk : ka = false ∧ kb = false := by
      have h1 := hR.card
      rw [Finset.card_insert_of_notMem hwF] at h1
      have h2 := size_lb2 D u v ka kb
      generalize (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))).card = c at h1 h2
      cases ka <;> cases kb
      · exact ⟨rfl, rfl⟩
      · exfalso
        have h2' : D.card ≤ c + (1 + 0) := h2
        omega
      · exfalso
        have h2' : D.card ≤ c + (0 + 1) := h2
        omega
      · exfalso
        have h2' : D.card ≤ c + (0 + 0) := h2
        omega
    obtain ⟨rfl, rfl⟩ := hkk
    have h1 := hR.card
    rw [Finset.card_insert_of_notMem hwF] at h1
    have h2 : D.card ≤ (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))).card + (1 + 1) :=
      size_lb2 D u v false false
    have hc : (insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v)))).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hwF]; omega
    obtain ⟨f, hf, hr⟩ := ih hc
    have huD : u ∉ insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact hwu h.symm
      · have := (Finset.mem_filter.mp h).2.1
        simp at this
    have hvD : v ∉ insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact hwv h.symm
      · have := (Finset.mem_filter.mp h).2.2
        simp at this
    have hsub : ∀ x ∈ insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))), x ≠ w → x ∈ D := by
      intro x hx hxw
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxw
      · exact Finset.mem_of_mem_filter _ h
    rcases hw with rfl | rfl
    · exact kw_step D _ u v (u &&& v) (fun _ i => !(u.testBit i)) f hu hv huv huD hvD hsub hf hr
        (fun e i h1 h2 h3 => and_cu u v e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv u v e i h1 h2 h3)
        (fun e i e' i' h => h.symm)
    · exact kw_step D _ u v (u ||| v) (fun e _ => u.testBit e) f hu hv huv huD hvD hsub hf hr
        (fun e i h1 h2 h3 => or_cu u v e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv u v e i h1 h2 h3)
        (fun e i e' i' _ => rfl)

-- bit lemmas for the raw operations

theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q

theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q

theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q

theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]

theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl

theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim

-- the rectangular hull of a 144-bit cell set, by shifts and masks only

def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)

def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)

theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]

theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]

theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp

theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp

/-- bit `12 * e` for every row `e < 12`. -/
def rowM : ℕ := 5445847423328601499764522166702896582657

theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩

/-- bit `12 * e` is set when row `e` of `p` is not empty. -/
def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM

/-- the union of the rows of `p` (12 bits). -/
def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095

def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)

/-- rectangular hull (rows of `p` times columns of `p`) of the cells of `p` below 144. -/
def hull (p : ℕ) : ℕ := hullC (Nat.land p full)

theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩

theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩

theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩

theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩

-- the test on the list of available cell sets (one 144-bit mask per live word)

/-- cells lying in at least two of the masks (`o`: union so far, `t`: result so far). -/
def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))

/-- hull of the private cells of `a` (`t`: the cells covered at least twice). -/
def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))

/-- every private hull lies inside its own mask and the hulls are pairwise disjoint. -/
def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))

/-- one propagation round. -/
def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0

def orL : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.lor a (orL l)

/-- one-round rectangle test of a state. -/
def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)

def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')

/-- a partition of the 144 cells into rectangles, one inside each mask. -/
structure Part (zs : List ((ℕ → Prop) × ℕ)) : Prop where
  rect : ∀ z ∈ zs, IsRect z.1
  bnd : ∀ z ∈ zs, ∀ q, z.1 q → q < 144
  disj : zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)
  cov : ∀ q, q < 144 → ∃ z ∈ zs, z.1 q
  sub : ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true

theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2

theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl

theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)

theorem orL_tb' (q : ℕ) : ∀ as : List ℕ, ∀ a ∈ as, a.testBit q = true →
    (orL as).testBit q = true := by
  intro as
  induction as with
  | nil => intro a ha; simp at ha
  | cons b l ih =>
    intro a ha h
    show (Nat.lor b (orL l)).testBit q = true
    rw [tb_lor]
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [h]; rfl
    · rw [ih a ha h]; simp

theorem Part.covR {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    covR (orL (zs.map Prod.snd)) = true := by
  apply covR_of
  intro q hq
  obtain ⟨z, hz, hzq⟩ := hP.cov q hq
  exact orL_tb' q _ z.2 (List.mem_map.mpr ⟨z, hz, rfl⟩) (hP.sub z hz q hzq)

/-- a tight reachable state has a rectangle partition inside the rectangles of its words. -/
theorem part_of_reach {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hlen : l.length = k + 1)
    (hR : Reach m l.toFinset k) :
    ∃ zs : List ((ℕ → Prop) × ℕ), zs.map Prod.snd = l.map rectW ∧ Part zs := by
  have hc : l.toFinset.card = k + 1 := by rw [List.toFinset_card_of_nodup hnd, hlen]
  obtain ⟨f, hf, hr⟩ := hR.kw hc
  refine ⟨l.map (fun w => ((fun q => q < 144 ∧ f (q / 12) (12 + q % 12) = w), rectW w)), ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · constructor
    · intro z hz
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      intro e i e' i' he hi he' hi' h1 h2
      have h1' : f ((12 * e + i) / 12) (12 + (12 * e + i) % 12) = w := h1.2
      have h2' : f ((12 * e' + i') / 12) (12 + (12 * e' + i') % 12) = w := h2.2
      have e1 : (12 * e + i) / 12 = e := by omega
      have e2 : (12 * e + i) % 12 = i := by omega
      have e3 : (12 * e' + i') / 12 = e' := by omega
      have e4 : (12 * e' + i') % 12 = i' := by omega
      have e5 : (12 * e + i') / 12 = e := by omega
      have e6 : (12 * e + i') % 12 = i' := by omega
      rw [e1, e2] at h1'
      rw [e3, e4] at h2'
      show 12 * e + i' < 144 ∧ f ((12 * e + i') / 12) (12 + (12 * e + i') % 12) = w
      rw [e5, e6]
      exact ⟨by omega, (hr e (12 + i) e' (12 + i') he he' (by omega) (by omega)
        (h1'.trans h2'.symm)).trans h1'⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) hnd
    · intro q hq
      have h := (hf (q / 12) (12 + q % 12) (by omega) (by omega)).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp h, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      have hq1 : q < 144 := hq.1
      have hq2 : f (q / 12) (12 + q % 12) = w := hq.2
      have h := hf (q / 12) (12 + q % 12) (by omega) (by omega)
      rw [hq2] at h
      have h3 := rectW_tb w (q / 12) (q % 12) (by omega) (Nat.mod_lt _ (by norm_num)) h.2.1 h.2.2
      rwa [Nat.div_add_mod] at h3

theorem rectOK1_sound {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hlen : l.length = k + 1)
    (hR : Reach m l.toFinset k) : rectOK1 l = true := by
  obtain ⟨zs, he, hP⟩ := part_of_reach hnd hlen hR
  unfold rectOK1
  rw [← he]
  exact avOK1_sound hP

/-- prune test: a tight state must pass the one-round rectangle test. -/
def rectP1 (l : List ℕ) (k : ℕ) : Bool := !(Nat.beq l.length (Nat.succ k)) || rectOK1 l

theorem rectP1_ok (m : Bool) : PruneOK m rectP1 := by
  intro l k hnd hR
  unfold rectP1
  cases h : Nat.beq l.length (Nat.succ k)
  · rfl
  · rw [rectOK1_sound hnd (Nat.eq_of_beq_eq_true h) hR]
    rfl

def tw' (l : List ℕ) : ℕ → ℕ → ℕ :=
  @List.rec ℕ (fun _ => ℕ → ℕ → ℕ) (fun _ t => t)
    (fun a _ ih o t => ih (Nat.lor o a) (Nat.lor t (Nat.land o a))) l

theorem tw'_eq (l : List ℕ) : ∀ o t : ℕ, tw' l o t = tw l o t := by
  induction l with
  | nil => intro o t; rfl
  | cons a l ih =>
    intro o t
    show tw' l (Nat.lor o a) (Nat.lor t (Nat.land o a)) = tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))
    exact ih _ _

def hullsOK' (t : ℕ) (l : List ℕ) : ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → Bool) (fun _ => true)
    (fun a _ ih acc => (fun h => band (Nat.beq (Nat.land h a) h)
      (band (Nat.beq (Nat.land acc h) 0) (ih (Nat.lor acc h)))) (priv t a)) l

theorem hullsOK'_eq (t : ℕ) (l : List ℕ) : ∀ acc : ℕ, hullsOK' t l acc = hullsOK t l acc := by
  induction l with
  | nil => intro acc; rfl
  | cons a l ih =>
    intro acc
    show band (Nat.beq (Nat.land (priv t a) a) (priv t a))
      (band (Nat.beq (Nat.land acc (priv t a)) 0) (hullsOK' t l (Nat.lor acc (priv t a)))) =
      (Nat.beq (Nat.land (priv t a) a) (priv t a) &&
        (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a))))
    rw [ih, band_eq, band_eq]

def mapW' (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun x _ ih => rectW' x :: ih) l

theorem mapW'_eq (l : List ℕ) : mapW' l = l.map rectW := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show rectW' x :: mapW' l = rectW x :: l.map rectW
    rw [ih, rectW'_eq]

/-- `rectP1` in kernel-friendly form. -/
def rectP1' (l : List ℕ) (k : ℕ) : Bool :=
  bor (bnot (Nat.beq (len' l) (Nat.succ k)))
    ((fun as => hullsOK' (tw' as 0 0) as 0) (mapW' l))

theorem rectP1'_eq (l : List ℕ) (k : ℕ) : rectP1' l k = rectP1 l k := by
  show bor (bnot (Nat.beq (len' l) (Nat.succ k))) (hullsOK' (tw' (mapW' l) 0 0) (mapW' l) 0) =
    (!(Nat.beq l.length (Nat.succ k)) || hullsOK (tw (l.map rectW) 0 0) (l.map rectW) 0)
  rw [bor_eq, bnot_eq, len'_eq, mapW'_eq, hullsOK'_eq, tw'_eq]

theorem rectP1'_ok (m : Bool) : PruneOK m rectP1' := by
  intro l k hnd hR
  rw [rectP1'_eq]
  exact rectP1_ok m l k hnd hR

-- ===== class rule (labels for words below a re-read word); K = 0 is the rectangle rule =====

/-- the cell (edge row `e`, independent row `i`) is separated by `x`. -/
def Pc (x e i : ℕ) : Prop := x.testBit e = true ∧ x.testBit i = false

def IsRect2 (S : ℕ → ℕ → Prop) : Prop := ∀ e i e' i' : ℕ, S e i → S e' i' → S e i'

theorem pc_rect (x : ℕ) : IsRect2 (Pc x) := fun _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩

/-- a structure of width `j` on the live set `D` (NOTES-search.md, section 4): owner `f` of every
cell, rectangular envelopes `env`, labels `c`, one rectangle `Pi n` per positive label. -/
structure KS (D : Finset ℕ) (j : ℕ) (f : ℕ → ℕ → ℕ) (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ)
    (Pi : ℕ → ℕ → ℕ → Prop) : Prop where
  own : ∀ e i, e < 12 → 12 ≤ i → f e i ∈ D ∧ env (f e i) e i
  envR : ∀ x ∈ D, IsRect2 (env x)
  envP : ∀ x ∈ D, ∀ e i, env x e i → Pc x e i
  s1 : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → c x = c y → ∀ e i, env x e i → env y e i → False
  s2 : ∀ x ∈ D, 1 ≤ c x → ∀ e i, env x e i → Pi (c x) e i
  piR : ∀ n, IsRect2 (Pi n)
  s3 : ∀ n e i, 1 ≤ n → Pi n e i → ∃ y ∈ D, 1 ≤ c y ∧ c y ≤ n ∧ Pc y e i
  lab : ∀ x ∈ D, c x ≤ j

theorem ks_done : KS {4095} 0 (fun _ _ => 4095) (fun _ e i => Pc 4095 e i) (fun _ => 0)
    (fun _ _ _ => False) := by
  constructor
  · intro e i he hi
    refine ⟨by simp, ?_, ?_⟩
    · rw [tb4095]; simpa using he
    · rw [tb4095]; simpa using hi
  · intro x _; exact pc_rect 4095
  · intro x hx e i h
    rw [Finset.mem_singleton.mp hx]; exact h
  · intro x hx y hy hxy
    exact absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy
  · intro x _ h; omega
  · intro n e i e' i' h; exact h.elim
  · intro n e i _ h; exact h.elim
  · intro x _; exact le_rfl

/-- labels after `x` became label 1: positive labels move up by one. -/
def shiftL (c : ℕ → ℕ) (x y : ℕ) : ℕ := if y = x then 1 else if c y = 0 then 0 else c y + 1

theorem shiftL_self (c : ℕ → ℕ) (x : ℕ) : shiftL c x x = 1 := by
  unfold shiftL; exact ite_p _ _ rfl

theorem shiftL_ne (c : ℕ → ℕ) (x y : ℕ) (h : y ≠ x) :
    (c y = 0 ∧ shiftL c x y = 0) ∨ (1 ≤ c y ∧ shiftL c x y = c y + 1) := by
  unfold shiftL
  rw [ite_n _ _ h]
  by_cases h0 : c y = 0
  · rw [ite_p _ _ h0]; exact Or.inl ⟨h0, rfl⟩
  · rw [ite_n _ _ h0]; exact Or.inr ⟨by omega, rfl⟩

/-- `x` is re-read: it gets a new label 1, its whole rectangle as envelope and as `Pi 1`. -/
theorem KS.promote {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) (x : ℕ) (hxD : x ∈ D) :
    KS D (j + 1) f (fun y e i => (y = x ∧ Pc x e i) ∨ (y ≠ x ∧ env y e i)) (shiftL c x)
      (fun n e i => (n = 1 ∧ Pc x e i) ∨ (2 ≤ n ∧ Pi (n - 1) e i)) := by
  constructor
  · intro e i he hi
    obtain ⟨h1, h2⟩ := h.own e i he hi
    refine ⟨h1, ?_⟩
    by_cases hx : f e i = x
    · exact Or.inl ⟨hx, hx ▸ h.envP _ h1 e i h2⟩
    · exact Or.inr ⟨hx, h2⟩
  · intro y hy e i e' i' h1 h2
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩ <;> rcases h2 with ⟨hx', h2⟩ | ⟨hx', h2⟩
    · exact Or.inl ⟨hx, pc_rect x e i e' i' h1 h2⟩
    · exact absurd hx hx'
    · exact absurd hx' hx
    · exact Or.inr ⟨hx, h.envR y hy e i e' i' h1 h2⟩
  · intro y hy e i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩
    · rw [hx]; exact h1
    · exact h.envP y hy e i h1
  · intro y hy z hz hyz hc e i h1 h2
    by_cases hyx : y = x
    · have hzx : z ≠ x := fun hh => hyz (hyx.trans hh.symm)
      rw [hyx, shiftL_self] at hc
      rcases shiftL_ne c x z hzx with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
    · by_cases hzx : z = x
      · rw [hzx, shiftL_self] at hc
        rcases shiftL_ne c x y hyx with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
      · have hcc : c y = c z := by
          rcases shiftL_ne c x y hyx with ⟨_, h3⟩ | ⟨_, h3⟩ <;>
            rcases shiftL_ne c x z hzx with ⟨_, h4⟩ | ⟨_, h4⟩ <;> omega
        rcases h1 with ⟨hx, _⟩ | ⟨_, h1⟩
        · exact hyx hx
        · rcases h2 with ⟨hx, _⟩ | ⟨_, h2⟩
          · exact hzx hx
          · exact h.s1 y hy z hz hyz hcc e i h1 h2
  · intro y hy hc e i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩
    · rw [hx, shiftL_self]; exact Or.inl ⟨rfl, h1⟩
    · rcases shiftL_ne c x y hx with ⟨_, h3⟩ | ⟨h4, h3⟩
      · omega
      · rw [h3]
        refine Or.inr ⟨by omega, ?_⟩
        rw [Nat.add_sub_cancel]
        exact h.s2 y hy h4 e i h1
  · intro n e i e' i' h1 h2
    rcases h1 with ⟨hn, h1⟩ | ⟨hn, h1⟩ <;> rcases h2 with ⟨hn', h2⟩ | ⟨hn', h2⟩
    · exact Or.inl ⟨hn, pc_rect x e i e' i' h1 h2⟩
    · omega
    · omega
    · exact Or.inr ⟨hn, h.piR _ e i e' i' h1 h2⟩
  · intro n e i hn h1
    rcases h1 with ⟨hn1, h1⟩ | ⟨hn2, h1⟩
    · exact ⟨x, hxD, by rw [shiftL_self], by rw [shiftL_self]; omega, h1⟩
    · obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 (n - 1) e i (by omega) h1
      by_cases hyx : y = x
      · exact ⟨y, hy, by rw [hyx, shiftL_self], by rw [hyx, shiftL_self]; omega, h5⟩
      · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩
        · omega
        · exact ⟨y, hy, by omega, by omega, h5⟩
  · intro y hy
    have := h.lab y hy
    by_cases hyx : y = x
    · rw [hyx, shiftL_self]; omega
    · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;> omega

/-- `x` is ready to absorb cells of the gate `w`: full envelope, positive label not above `w`'s. -/
def Prom (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (w x : ℕ) : Prop :=
  (∀ e i, Pc x e i → env x e i) ∧ 1 ≤ c x ∧ (1 ≤ c w → c x ≤ c w)

theorem prom_self (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (w x : ℕ) :
    Prom (fun y e i => (y = x ∧ Pc x e i) ∨ (y ≠ x ∧ env y e i)) (shiftL c x) w x := by
  refine ⟨fun e i h => Or.inl ⟨rfl, h⟩, by rw [shiftL_self], fun h => by rw [shiftL_self]; exact h⟩

theorem prom_other (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (w x y : ℕ) (hyx : y ≠ x) (hwx : w ≠ x)
    (h : Prom env c w y) :
    Prom (fun y e i => (y = x ∧ Pc x e i) ∨ (y ≠ x ∧ env y e i)) (shiftL c x) w y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun e i hp => Or.inr ⟨hyx, h1 e i hp⟩, ?_, ?_⟩
  · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;> omega
  · intro hw
    rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;>
      rcases shiftL_ne c x w hwx with ⟨_, h7⟩ | ⟨_, h7⟩ <;> omega

/-- promote the kept operands of a step. -/
theorem ks_prom {D' : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (hK : KS D' j f env c Pi) (u v w : ℕ) (_huw : u ≠ w) (hvw : v ≠ w)
    (huv : u ≠ v) (ka kb : Bool) (hua : u ∈ D' ↔ ka = true) (hvb : v ∈ D' ↔ kb = true) :
    ∃ (j2 : ℕ) (env2 : ℕ → ℕ → ℕ → Prop) (c2 : ℕ → ℕ) (Pi2 : ℕ → ℕ → ℕ → Prop),
      KS D' j2 f env2 c2 Pi2 ∧ j2 = j + (cond ka 1 0 + cond kb 1 0) ∧
      (u ∈ D' → Prom env2 c2 w u) ∧ (v ∈ D' → Prom env2 c2 w v) := by
  cases ka <;> cases kb
  · exact ⟨j, env, c, Pi, hK, rfl, fun h => Bool.noConfusion (hua.mp h),
      fun h => Bool.noConfusion (hvb.mp h)⟩
  · exact ⟨_, _, _, _, hK.promote v (hvb.mpr rfl), rfl, fun h => Bool.noConfusion (hua.mp h),
      fun _ => prom_self env c w v⟩
  · exact ⟨_, _, _, _, hK.promote u (hua.mpr rfl), rfl, fun _ => prom_self env c w u,
      fun h => Bool.noConfusion (hvb.mp h)⟩
  · exact ⟨_, _, _, _, (hK.promote u (hua.mpr rfl)).promote v (hvb.mpr rfl), rfl,
      fun _ => prom_other _ _ w v u huv (Ne.symm hvw) (prom_self env c w u),
      fun _ => prom_self _ _ w v⟩

/-- one backward step: the gate `w` hands its cells, envelope and label to its operands. -/
theorem KS.step {D D' : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D' j f env c Pi) (u v w : ℕ) (hu : u ∈ D) (hv : v ∈ D)
    (huv : u ≠ v) (hwD : w ∉ D) (hw : w ∈ D') (hD' : ∀ x ∈ D', x ≠ w → x ∈ D)
    (cc : ℕ → ℕ → Bool)
    (hcu : ∀ e i, Pc w e i → cc e i = true → Pc u e i)
    (hcv : ∀ e i, Pc w e i → cc e i = false → Pc v e i)
    (hcr : ∀ (b : Bool) (e i e' i' : ℕ), cc e i = b → cc e' i' = b → cc e i' = b)
    (hku : u ∈ D' → Prom env c w u) (hkv : v ∈ D' → Prom env c w v) :
    ∃ (f2 : ℕ → ℕ → ℕ) (env2 : ℕ → ℕ → ℕ → Prop) (c2 : ℕ → ℕ), KS D j f2 env2 c2 Pi := by
  have hc2a : ∀ x, x ∈ D' → (if x ∈ D' then c x else c w) = c x := fun x hx => ite_p _ _ hx
  have hc2b : ∀ x, x ∉ D' → (if x ∈ D' then c x else c w) = c w := fun x hx => ite_n _ _ hx
  refine ⟨fun e i => if f e i = w then cond (cc e i) u v else f e i,
    fun x e i => (x ∈ D' ∧ env x e i) ∨
      (x ∉ D' ∧ env w e i ∧ ((x = u ∧ cc e i = true) ∨ (x = v ∧ cc e i = false))),
    fun x => if x ∈ D' then c x else c w, ?_⟩
  constructor
  · intro e i he hi
    obtain ⟨h1, h2⟩ := h.own e i he hi
    show (if f e i = w then cond (cc e i) u v else f e i) ∈ D ∧
      (((if f e i = w then cond (cc e i) u v else f e i) ∈ D' ∧
        env (if f e i = w then cond (cc e i) u v else f e i) e i) ∨
      ((if f e i = w then cond (cc e i) u v else f e i) ∉ D' ∧ env w e i ∧
        (((if f e i = w then cond (cc e i) u v else f e i) = u ∧ cc e i = true) ∨
         ((if f e i = w then cond (cc e i) u v else f e i) = v ∧ cc e i = false))))
    by_cases hfw : f e i = w
    · rw [ite_p _ _ hfw]
      rw [hfw] at h2
      have hpw := h.envP w hw e i h2
      cases hcc : cc e i
      · refine ⟨hv, ?_⟩
        by_cases hvD : v ∈ D'
        · exact Or.inl ⟨hvD, (hkv hvD).1 e i (hcv e i hpw hcc)⟩
        · exact Or.inr ⟨hvD, h2, Or.inr ⟨rfl, rfl⟩⟩
      · refine ⟨hu, ?_⟩
        by_cases huD : u ∈ D'
        · exact Or.inl ⟨huD, (hku huD).1 e i (hcu e i hpw hcc)⟩
        · exact Or.inr ⟨huD, h2, Or.inl ⟨rfl, rfl⟩⟩
    · rw [ite_n _ _ hfw]
      exact ⟨hD' _ h1 hfw, Or.inl ⟨h1, h2⟩⟩
  · intro x _ e i e' i' h1 h2
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1, h1c⟩ <;> rcases h2 with ⟨hx', h2⟩ | ⟨hx', h2, h2c⟩
    · exact Or.inl ⟨hx, h.envR x hx e i e' i' h1 h2⟩
    · exact absurd hx hx'
    · exact absurd hx' hx
    · refine Or.inr ⟨hx, h.envR w hw e i e' i' h1 h2, ?_⟩
      rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩ <;> rcases h2c with ⟨hxu', hc2⟩ | ⟨hxv', hc2⟩
      · exact Or.inl ⟨hxu, hcr true e i e' i' hc1 hc2⟩
      · exact absurd (hxu.symm.trans hxv') huv
      · exact absurd (hxu'.symm.trans hxv) huv
      · exact Or.inr ⟨hxv, hcr false e i e' i' hc1 hc2⟩
  · intro x _ e i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨_, h1, h1c⟩
    · exact h.envP x hx e i h1
    · have hpw := h.envP w hw e i h1
      rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩
      · rw [hxu]; exact hcu e i hpw hc1
      · rw [hxv]; exact hcv e i hpw hc1
  · intro x hx y hy hxy hc e i h1 h2
    have hxw : x ≠ w := fun hh => hwD (hh ▸ hx)
    have hyw : y ≠ w := fun hh => hwD (hh ▸ hy)
    have hc' : (if x ∈ D' then c x else c w) = (if y ∈ D' then c y else c w) := hc
    rcases h1 with ⟨hx', h1⟩ | ⟨hx', h1, h1c⟩ <;> rcases h2 with ⟨hy', h2⟩ | ⟨hy', h2, h2c⟩
    · rw [hc2a x hx', hc2a y hy'] at hc'
      exact h.s1 x hx' y hy' hxy hc' e i h1 h2
    · rw [hc2a x hx', hc2b y hy'] at hc'
      exact h.s1 x hx' w hw hxw hc' e i h1 h2
    · rw [hc2b x hx', hc2a y hy'] at hc'
      exact h.s1 w hw y hy' (Ne.symm hyw) hc' e i h1 h2
    · rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩ <;> rcases h2c with ⟨hyu, hc2⟩ | ⟨hyv, hc2⟩
      · exact hxy (hxu.trans hyu.symm)
      · rw [hc1] at hc2; exact Bool.noConfusion hc2
      · rw [hc1] at hc2; exact Bool.noConfusion hc2
      · exact hxy (hxv.trans hyv.symm)
  · intro x _ hc e i h1
    have hc' : 1 ≤ (if x ∈ D' then c x else c w) := hc
    show Pi (if x ∈ D' then c x else c w) e i
    rcases h1 with ⟨hx', h1⟩ | ⟨hx', h1, _⟩
    · rw [hc2a x hx'] at hc' ⊢
      exact h.s2 x hx' hc' e i h1
    · rw [hc2b x hx'] at hc' ⊢
      exact h.s2 w hw hc' e i h1
  · exact h.piR
  · intro n e i hn h1
    obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 n e i hn h1
    show ∃ y ∈ D, 1 ≤ (if y ∈ D' then c y else c w) ∧ (if y ∈ D' then c y else c w) ≤ n ∧ Pc y e i
    by_cases hyw : y = w
    · rw [hyw] at h3 h4 h5
      cases hcc : cc e i
      · refine ⟨v, hv, ?_, ?_, hcv e i h5 hcc⟩
        · by_cases hvD : v ∈ D'
          · rw [hc2a v hvD]; exact (hkv hvD).2.1
          · rw [hc2b v hvD]; exact h3
        · by_cases hvD : v ∈ D'
          · rw [hc2a v hvD]; exact le_trans ((hkv hvD).2.2 h3) h4
          · rw [hc2b v hvD]; exact h4
      · refine ⟨u, hu, ?_, ?_, hcu e i h5 hcc⟩
        · by_cases huD : u ∈ D'
          · rw [hc2a u huD]; exact (hku huD).2.1
          · rw [hc2b u huD]; exact h3
        · by_cases huD : u ∈ D'
          · rw [hc2a u huD]; exact le_trans ((hku huD).2.2 h3) h4
          · rw [hc2b u huD]; exact h4
    · exact ⟨y, hD' y hy hyw, by rw [hc2a y hy]; exact h3, by rw [hc2a y hy]; exact h4, h5⟩
  · intro x _
    show (if x ∈ D' then c x else c w) ≤ j
    by_cases hx' : x ∈ D'
    · rw [hc2a x hx']; exact h.lab x hx'
    · rw [hc2b x hx']; exact h.lab w hw

theorem cond_sum (b : Bool) : (cond b 1 0 : ℕ) + cond b 0 1 = 1 := by cases b <;> rfl

/-- **Lemma A.**  A state that reaches the target in `k` steps carries a structure whose width is
at most the number of spare reads `k + 1 - |D|`. -/
theorem Reach.ks {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) :
    ∃ (j : ℕ) (f : ℕ → ℕ → ℕ) (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (Pi : ℕ → ℕ → ℕ → Prop),
      KS D j f env c Pi ∧ j + D.card ≤ k + 1 := by
  induction h with
  | done k => exact ⟨0, _, _, _, _, ks_done, by simp⟩
  | step D k u v w ka kb hu hv hw hd hb hR ih =>
    obtain ⟨j, f, env, c, Pi, hK, hj⟩ := ih
    have hwD : w ∉ D := fun hm => by
      have := hd w hm
      rw [blk_refl] at this
      exact Bool.noConfusion this
    have hwu : w ≠ u := fun h => hwD (h ▸ hu)
    have hwv : w ≠ v := fun h => hwD (h ▸ hv)
    have huv : u ≠ v := by
      rintro rfl
      rcases hw with hw | hw
      · rw [Nat.and_self] at hw; exact hwu hw
      · rw [Nat.or_self] at hw; exact hwu hw
    have hwF : w ∉ D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwD (Finset.mem_of_mem_filter _ hm)
    rw [Finset.card_insert_of_notMem hwF] at hj
    have hsz := size_lb2 D u v ka kb
    have hua : u ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ↔
        ka = true := by
      rw [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (h | ⟨_, h, _⟩)
        · exact absurd h.symm hwu
        · exact h.resolve_right (fun hh => hh rfl)
      · intro h
        exact Or.inr ⟨hu, Or.inl h, Or.inr huv⟩
    have hvb : v ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ↔
        kb = true := by
      rw [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (h | ⟨_, _, h⟩)
        · exact absurd h.symm hwv
        · exact h.resolve_right (fun hh => hh rfl)
      · intro h
        exact Or.inr ⟨hv, Or.inr (Ne.symm huv), Or.inl h⟩
    obtain ⟨j2, env2, c2, Pi2, hK2, hj2, hpu, hpv⟩ :=
      ks_prom hK u v w (Ne.symm hwu) (Ne.symm hwv) huv ka kb hua hvb
    have hD' : ∀ x ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))),
        x ≠ w → x ∈ D := by
      intro x hx hxw
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxw
      · exact Finset.mem_of_mem_filter _ h
    have hfin : ∃ (f2 : ℕ → ℕ → ℕ) (env3 : ℕ → ℕ → ℕ → Prop) (c3 : ℕ → ℕ),
        KS D j2 f2 env3 c3 Pi2 := by
      rcases hw with rfl | rfl
      · exact hK2.step u v (u &&& v) hu hv huv hwD (Finset.mem_insert_self _ _) hD'
          (fun _ i => !(u.testBit i))
          (fun e i h1 h3 => and_cu u v e i h1.1 h1.2 h3)
          (fun e i h1 h3 => and_cv u v e i h1.1 h1.2 h3)
          (fun b e i e' i' _ h2 => h2) hpu hpv
      · exact hK2.step u v (u ||| v) hu hv huv hwD (Finset.mem_insert_self _ _) hD'
          (fun e _ => u.testBit e)
          (fun e i h1 h3 => or_cu u v e i h1.1 h1.2 h3)
          (fun e i h1 h3 => or_cv u v e i h1.1 h1.2 h3)
          (fun b e i e' i' h1 _ => h1) hpu hpv
    obtain ⟨f2, env3, c3, hK3⟩ := hfin
    refine ⟨j2, f2, env3, c3, Pi2, hK3, ?_⟩
    have e1 := cond_sum ka
    have e2 := cond_sum kb
    omega

-- the structure in mask coordinates (cell `q = 12 * e + i'`, `i = 12 + i'`), keyed by the words of a list

structure MS (l : List ℕ) (j : ℕ) (Env : ℕ → ℕ → Prop) (c : ℕ → ℕ) (PiM : ℕ → ℕ → Prop) : Prop where
  own : ∀ q, q < 144 → ∃ x ∈ l, Env x q
  envR : ∀ x ∈ l, IsRect (Env x)
  envB : ∀ x ∈ l, ∀ q, Env x q → q < 144 ∧ (rectW x).testBit q = true
  s1 : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → c x = c y → ∀ q, Env x q → Env y q → False
  s2 : ∀ x ∈ l, 1 ≤ c x → ∀ q, Env x q → PiM (c x) q
  piR : ∀ n, IsRect (PiM n)
  s3 : ∀ n q, 1 ≤ n → PiM n q → ∃ y ∈ l, 1 ≤ c y ∧ c y ≤ n ∧ (rectW y).testBit q = true
  lab : ∀ x ∈ l, c x ≤ j

theorem rect_conv (S : ℕ → ℕ → Prop) (hS : IsRect2 S) :
    IsRect (fun q => q < 144 ∧ S (q / 12) (12 + q % 12)) := by
  intro e i e' i' he hi he' hi' h1 h2
  have h1' : S ((12 * e + i) / 12) (12 + (12 * e + i) % 12) := h1.2
  have h2' : S ((12 * e' + i') / 12) (12 + (12 * e' + i') % 12) := h2.2
  have e1 : (12 * e + i) / 12 = e := by omega
  have e2 : (12 * e + i) % 12 = i := by omega
  have e3 : (12 * e' + i') / 12 = e' := by omega
  have e4 : (12 * e' + i') % 12 = i' := by omega
  have e5 : (12 * e + i') / 12 = e := by omega
  have e6 : (12 * e + i') % 12 = i' := by omega
  rw [e1, e2] at h1'
  rw [e3, e4] at h2'
  show 12 * e + i' < 144 ∧ S ((12 * e + i') / 12) (12 + (12 * e + i') % 12)
  rw [e5, e6]
  exact ⟨by omega, hS _ _ _ _ h1' h2'⟩

theorem pc_bit (x q : ℕ) (hq : q < 144) (h : Pc x (q / 12) (12 + q % 12)) :
    (rectW x).testBit q = true := by
  have h3 := rectW_tb x (q / 12) (q % 12) (by omega) (Nat.mod_lt _ (by norm_num)) h.1 h.2
  rwa [Nat.div_add_mod] at h3

theorem KS.toMS {l : List ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS l.toFinset j f env c Pi) :
    MS l j (fun x q => q < 144 ∧ env x (q / 12) (12 + q % 12)) c
      (fun n q => q < 144 ∧ Pi n (q / 12) (12 + q % 12)) := by
  constructor
  · intro q hq
    obtain ⟨h1, h2⟩ := h.own (q / 12) (12 + q % 12) (by omega) (by omega)
    exact ⟨_, List.mem_toFinset.mp h1, hq, h2⟩
  · intro x hx
    exact rect_conv _ (h.envR x (List.mem_toFinset.mpr hx))
  · intro x hx q hq
    exact ⟨hq.1, pc_bit x q hq.1 (h.envP x (List.mem_toFinset.mpr hx) _ _ hq.2)⟩
  · intro x hx y hy hxy hc q h1 h2
    exact h.s1 x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy) hxy hc _ _ h1.2 h2.2
  · intro x hx hc q h1
    exact ⟨h1.1, h.s2 x (List.mem_toFinset.mpr hx) hc _ _ h1.2⟩
  · intro n
    exact rect_conv _ (h.piR n)
  · intro n q hn h1
    obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 n _ _ hn h1.2
    exact ⟨y, List.mem_toFinset.mp hy, h3, h4, pc_bit y q h1.1 h5⟩
  · intro x hx
    exact h.lab x (List.mem_toFinset.mpr hx)

/-- the private hull of a word lies in its envelope. -/
theorem MS.priv_env {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop}
    (hM : MS l j Env c PiM) : ∀ y ∈ l, ∀ q,
    (priv (tw (l.map rectW) 0 0) (rectW y)).testBit q = true → Env y q := by
  intro y hy q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land (rectW y) (Nat.xor (tw (l.map rectW) 0 0) full)).testBit x = true → Env y x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (l.map rectW) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z, hz, hzq⟩ := hM.own x hx
    by_cases hzz : z = y
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) l hpw z hz y hy hzz
        ⟨(hM.envB z hz x hzq).2, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hM.envR y hy (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

/-- a valid labelling of the words of `l` with `K` spare reads (`T` = cells in at least two
rectangles, `priv T (rectW x)` = hull of the private cells of `x`):
labels at most `K`; words with the same label have disjoint private hulls; for every label `i ≥ 1`
the hull of any cell set inside the private hulls of the words labelled `i` is covered by the
rectangles of the words labelled `1..i`; every private hull lies in its own rectangle.
(Conditions (1), (2) of the class rule follow: restrict `c` to the conflict words; the rule's cover
set additionally contains the conflict-free words.) -/
def ValidLab (l : List ℕ) (K : ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ x ∈ l, c x ≤ K) ∧
  (∀ x ∈ l, ∀ y ∈ l, x ≠ y → c x = c y →
    Nat.land (priv (tw (l.map rectW) 0 0) (rectW x)) (priv (tw (l.map rectW) 0 0) (rectW y)) = 0) ∧
  (∀ i U : ℕ, 1 ≤ i →
    (∀ q, U.testBit q = true →
      ∃ x ∈ l, c x = i ∧ (priv (tw (l.map rectW) 0 0) (rectW x)).testBit q = true) →
    ∀ q, (hull U).testBit q = true → ∃ y ∈ l, 1 ≤ c y ∧ c y ≤ i ∧ (rectW y).testBit q = true) ∧
  (∀ x ∈ l, ∀ q, (priv (tw (l.map rectW) 0 0) (rectW x)).testBit q = true →
    (rectW x).testBit q = true)

theorem MS.validLab {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop}
    (hM : MS l j Env c PiM) (K : ℕ) (hK : j ≤ K) : ValidLab l K c := by
  refine ⟨fun x hx => le_trans (hM.lab x hx) hK, ?_, ?_, ?_⟩
  · intro x hx y hy hxy hc
    exact land_disj _ _ (fun q h1 h2 =>
      hM.s1 x hx y hy hxy hc q (hM.priv_env x hx q h1) (hM.priv_env y hy q h2))
  · intro i U hi hU q hq
    obtain ⟨_, a, e', ha, he', h1, h2⟩ := hull_spec _ q hq
    obtain ⟨x1, hx1, hc1, hb1⟩ := hU _ h1
    obtain ⟨x2, hx2, hc2, hb2⟩ := hU _ h2
    have hp1 := hM.s2 x1 hx1 (by omega) _ (hM.priv_env x1 hx1 _ hb1)
    have hp2 := hM.s2 x2 hx2 (by omega) _ (hM.priv_env x2 hx2 _ hb2)
    rw [hc1] at hp1
    rw [hc2] at hp2
    have h3 := hM.piR i (q / 12) a e' (q % 12) (by omega) ha he' (Nat.mod_lt _ (by norm_num))
      hp1 hp2
    rw [Nat.div_add_mod] at h3
    exact hM.s3 i q hi h3
  · intro x hx q hq
    exact (hM.envB x hx q (hM.priv_env x hx q hq)).2

/-- **Lemma A + B, statement form.**  A state that reaches the target (either mode `m`) has a valid
labelling with `K = k + 1 - |l|` labels above 0. -/
theorem reach_validLab {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hR : Reach m l.toFinset k) :
    ∃ c : ℕ → ℕ, ValidLab l (Nat.sub (Nat.succ k) l.length) c := by
  obtain ⟨j, f, env, c, Pi, hK, hj⟩ := hR.ks
  rw [List.toFinset_card_of_nodup hnd] at hj
  exact ⟨c, hK.toMS.validLab _ (by
    show j ≤ (k + 1) - l.length
    omega)⟩

-- CLASS RULE as a Bool function (specification: cert/spec.py `class_rule`, NOTES-search.md 3.4).
-- Uses `rectW`, `full`, `band`, `bor`, `bnot`, `len'` (Core) and `tw`, `priv`, `hull` (RectPart).
-- Packed fields: field `i` of `x` = bits `144 * i .. 144 * i + 143`.

def fld (x i : ℕ) : ℕ := Nat.land (Nat.shiftRight x (Nat.mul 144 i)) full

def put (x i v : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft v (Nat.mul 144 i))

/-- `h ⊆ c` as cell sets. -/
def subM (h c : ℕ) : Bool := Nat.beq (Nat.land h c) h

/-- condition (2) for the labels `K - n + 1 .. K`: the hull of class `i` (field `i` of `hs`) is
covered by `bc` (free words and words not labelled yet) and the classes `1 .. i` (fields of `cs`);
`pre` = union of the fields `1 .. K - n` of `cs`. -/
def chkA (bc hs cs K : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, pre =>
    subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))) &&
    chkA bc hs cs K n (Nat.lor pre (fld cs (Nat.sub K n)))

/-- try the labels `K - n + 1 .. K` (so `n = K + 1` tries `0 .. K`) for a word with mask `a` and
private hull `h`.  `us`: union of the private hulls per label, `hs`: hull of that union,
`cs`: union of the masks per label. -/
def tryL (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs : ℕ) : ℕ → Bool
  | 0 => false
  | n + 1 =>
    (Nat.beq (Nat.land (fld us (Nat.sub K n)) h) 0 &&
      (chkA bc (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
          (put cs (Nat.sub K n) a) K K 0 &&
        cont (put us (Nat.sub K n) h)
          (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
          (put cs (Nat.sub K n) a))) ||
    tryL K bc a h cont us hs cs n

/-- union of the masks (field 0) of the items. -/
def orA : List ℕ → ℕ
  | [] => 0
  | it :: r => Nat.lor (fld it 0) (orA r)

/-- branch and bound over the labels of the conflict words; item = mask (field 0), private hull
(field 1). -/
def go (K base : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [] => fun _ _ _ => true
  | it :: rest => fun us hs cs =>
    tryL K (Nat.lor base (orA rest)) (fld it 0) (fld it 1) (go K base rest) us hs cs (Nat.succ K)

/-- items of the words whose private hull meets another private hull (`t2`: cells in at least two
private hulls). -/
def vs (t t2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: l => cond (Nat.beq (Nat.land (priv t a) t2) 0) (vs t t2 l)
      (put (Nat.land a full) 1 (priv t a) :: vs t t2 l)

/-- union of the masks of the other (free) words. -/
def fcov (t t2 : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => cond (Nat.beq (Nat.land (priv t a) t2) 0) (Nat.lor a (fcov t t2 l)) (fcov t t2 l)

/-- number of items of `all` whose private hull meets that of `x`. -/
def degI (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: l => cond (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0) (degI x l) (Nat.succ (degI x l))

def insD (all : List ℕ) (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: l => cond (Nat.blt (degI y all) (degI x all)) (x :: y :: l) (y :: insD all x l)

/-- the items by decreasing degree (only a heuristic order; any permutation is sound). -/
def sortD (all : List ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: l => insD all x (sortD all l)

theorem insD_perm (all : List ℕ) (x : ℕ) : ∀ l : List ℕ, (insD all x l).Perm (x :: l) := by
  intro l
  induction l with
  | nil => exact List.Perm.refl _
  | cons y l ih =>
    unfold insD
    cases Nat.blt (degI y all) (degI x all)
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y l)
    · exact List.Perm.refl _

theorem sortD_perm (all : List ℕ) : ∀ l : List ℕ, (sortD all l).Perm l := by
  intro l
  induction l with
  | nil => exact List.Perm.refl _
  | cons x l ih => exact (insD_perm all x _).trans (List.Perm.cons x ih)

def classP3 (K t t2 : ℕ) (as : List ℕ) : Bool :=
  go K (fcov t t2 as)
    (cond (Nat.blt 1 K) (sortD (vs t t2 as) (vs t t2 as)) (vs t t2 as)) 0 0 0

def classP2 (K : ℕ) (as : List ℕ) (t : ℕ) : Bool := classP3 K t (tw (as.map (priv t)) 0 0) as

/-- the class rule on a live list `l` with `k` steps left (`K = k + 1 - |l|`). -/
def classP (l : List ℕ) (k : ℕ) : Bool :=
  classP2 (Nat.sub (Nat.succ k) l.length) (l.map rectW) (tw (l.map rectW) 0 0)

-- kernel-friendly twins (raw recursors)

def chkA' (bc hs cs K n : ℕ) : ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → Bool) (fun _ => true)
    (fun n ih pre => band (subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))))
      (ih (Nat.lor pre (fld cs (Nat.sub K n))))) n

theorem chkA'_eq (bc hs cs K n : ℕ) : ∀ pre : ℕ, chkA' bc hs cs K n pre = chkA bc hs cs K n pre := by
  induction n with
  | zero => intro pre; rfl
  | succ n ih =>
    intro pre
    show band (subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))))
      (chkA' bc hs cs K n (Nat.lor pre (fld cs (Nat.sub K n)))) =
      (subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))) &&
        chkA bc hs cs K n (Nat.lor pre (fld cs (Nat.sub K n))))
    rw [ih, band_eq]

def tryL' (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs n : ℕ) : Bool :=
  @Nat.rec (fun _ => Bool) false
    (fun n ih => bor
      (band (Nat.beq (Nat.land (fld us (Nat.sub K n)) h) 0)
        (band (chkA' bc (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a) K K 0)
          (cont (put us (Nat.sub K n) h)
            (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a))))
      ih) n

theorem tryL'_eq (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs n : ℕ) :
    tryL' K bc a h cont us hs cs n = tryL K bc a h cont us hs cs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show bor
      (band (Nat.beq (Nat.land (fld us (Nat.sub K n)) h) 0)
        (band (chkA' bc (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a) K K 0)
          (cont (put us (Nat.sub K n) h)
            (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a))))
      (tryL' K bc a h cont us hs cs n) = tryL K bc a h cont us hs cs (n + 1)
    rw [ih, bor_eq, band_eq, band_eq, chkA'_eq]
    rfl

def orA' (l : List ℕ) : ℕ := @List.rec ℕ (fun _ => ℕ) 0 (fun it _ ih => Nat.lor (fld it 0) ih) l

theorem orA'_eq (l : List ℕ) : orA' l = orA l := by
  induction l with
  | nil => rfl
  | cons it r ih => show Nat.lor (fld it 0) (orA' r) = Nat.lor (fld it 0) (orA r); rw [ih]

def go' (K base : ℕ) (l : List ℕ) : ℕ → ℕ → ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
    (fun it rest ih us hs cs =>
      tryL' K (Nat.lor base (orA' rest)) (fld it 0) (fld it 1) ih us hs cs (Nat.succ K)) l

theorem go'_eq (K base : ℕ) (l : List ℕ) : go' K base l = go K base l := by
  induction l with
  | nil => rfl
  | cons it rest ih =>
    funext us hs cs
    show tryL' K (Nat.lor base (orA' rest)) (fld it 0) (fld it 1) (go' K base rest) us hs cs
      (Nat.succ K) = tryL K (Nat.lor base (orA rest)) (fld it 0) (fld it 1) (go K base rest) us hs cs
      (Nat.succ K)
    rw [ih, orA'_eq, tryL'_eq]

def vs' (t t2 : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) []
    (fun a _ ih => @Bool.rec (fun _ => List ℕ) (put (Nat.land a full) 1 (priv t a) :: ih) ih
      (Nat.beq (Nat.land (priv t a) t2) 0)) l

theorem vs'_eq (t t2 : ℕ) (l : List ℕ) : vs' t t2 l = vs t t2 l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show @Bool.rec (fun _ => List ℕ) (put (Nat.land a full) 1 (priv t a) :: vs' t t2 l) (vs' t t2 l)
      (Nat.beq (Nat.land (priv t a) t2) 0) =
      cond (Nat.beq (Nat.land (priv t a) t2) 0) (vs t t2 l)
        (put (Nat.land a full) 1 (priv t a) :: vs t t2 l)
    rw [ih]
    cases Nat.beq (Nat.land (priv t a) t2) 0 <;> rfl

def fcov' (t t2 : ℕ) (l : List ℕ) : ℕ :=
  @List.rec ℕ (fun _ => ℕ) 0
    (fun a _ ih => @Bool.rec (fun _ => ℕ) ih (Nat.lor a ih) (Nat.beq (Nat.land (priv t a) t2) 0)) l

theorem fcov'_eq (t t2 : ℕ) (l : List ℕ) : fcov' t t2 l = fcov t t2 l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show @Bool.rec (fun _ => ℕ) (fcov' t t2 l) (Nat.lor a (fcov' t t2 l))
      (Nat.beq (Nat.land (priv t a) t2) 0) =
      cond (Nat.beq (Nat.land (priv t a) t2) 0) (Nat.lor a (fcov t t2 l)) (fcov t t2 l)
    rw [ih]
    cases Nat.beq (Nat.land (priv t a) t2) 0 <;> rfl

def degI' (x : ℕ) (l : List ℕ) : ℕ :=
  @List.rec ℕ (fun _ => ℕ) 0
    (fun y _ ih => @Bool.rec (fun _ => ℕ) (Nat.succ ih) ih
      (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0)) l

theorem degI'_eq (x : ℕ) (l : List ℕ) : degI' x l = degI x l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    show @Bool.rec (fun _ => ℕ) (Nat.succ (degI' x l)) (degI' x l)
      (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0) =
      cond (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0) (degI x l) (Nat.succ (degI x l))
    rw [ih]
    cases Nat.beq (Nat.land (fld y 1) (fld x 1)) 0 <;> rfl

def insD' (all : List ℕ) (x : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [x]
    (fun y t ih => @Bool.rec (fun _ => List ℕ) (y :: ih) (x :: y :: t)
      (Nat.blt (degI' y all) (degI' x all))) l

theorem insD'_eq (all : List ℕ) (x : ℕ) (l : List ℕ) : insD' all x l = insD all x l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    show @Bool.rec (fun _ => List ℕ) (y :: insD' all x l) (x :: y :: l)
      (Nat.blt (degI' y all) (degI' x all)) =
      cond (Nat.blt (degI y all) (degI x all)) (x :: y :: l) (y :: insD all x l)
    rw [ih, degI'_eq, degI'_eq]
    cases Nat.blt (degI y all) (degI x all) <;> rfl

def sortD' (all : List ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun x _ ih => insD' all x ih) l

theorem sortD'_eq (all : List ℕ) (l : List ℕ) : sortD' all l = sortD all l := by
  induction l with
  | nil => rfl
  | cons x l ih => show insD' all x (sortD' all l) = insD all x (sortD all l); rw [ih, insD'_eq]

def mapP' (t : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun a _ ih => priv t a :: ih) l

theorem mapP'_eq (t : ℕ) (l : List ℕ) : mapP' t l = l.map (priv t) := by
  induction l with
  | nil => rfl
  | cons a l ih => show priv t a :: mapP' t l = priv t a :: l.map (priv t); rw [ih]

/-- `classP` in kernel-friendly form (`as`: evaluated mask list). -/
def classQ (K : ℕ) (as : List ℕ) : Bool :=
  (fun t => (fun t2 => (fun items =>
      go' K (fcov' t t2 as)
        (@Bool.rec (fun _ => List ℕ) items (sortD' items items) (Nat.blt 1 K)) 0 0 0)
    (vs' t t2 as)) (tw' (mapP' t as) 0 0)) (tw' as 0 0)

def classP' (l : List ℕ) (k : ℕ) : Bool := classQ (Nat.sub (Nat.succ k) (len' l)) (mapW' l)

theorem classP'_eq (l : List ℕ) (k : ℕ) : classP' l k = classP l k := by
  show go' _ (fcov' _ _ (mapW' l))
    (@Bool.rec (fun _ => List ℕ) (vs' _ _ (mapW' l)) (sortD' (vs' _ _ (mapW' l)) (vs' _ _ (mapW' l)))
      (Nat.blt 1 (Nat.sub (Nat.succ k) (len' l)))) 0 0 0 = classP l k
  rw [mapW'_eq, len'_eq, tw'_eq, mapP'_eq, tw'_eq, go'_eq, fcov'_eq, vs'_eq, sortD'_eq]
  unfold classP classP2 classP3
  cases Nat.blt 1 (Nat.sub (Nat.succ k) l.length) <;> rfl

/-- private hull of the word `x` in the live list `l`. -/
def privH (l : List ℕ) (x : ℕ) : ℕ := priv (tw (l.map rectW) 0 0) (rectW x)

/-- cells lying in at least two private hulls. -/
def t2Of (l : List ℕ) : ℕ := tw ((l.map rectW).map (priv (tw (l.map rectW) 0 0))) 0 0

/-- `x` is a conflict word (its private hull meets another private hull). -/
def isConf (l : List ℕ) (x : ℕ) : Prop := Nat.land (privH l x) (t2Of l) ≠ 0

/-- a valid labelling of the conflict words (NOTES-search.md 3.4): labels `0..K` on the conflict
words, (1) conflicting words get different labels, (2) for `i ≥ 1` the hull of any cell set inside
the private hulls of class `i` is covered by the free words and the classes `1..i`. -/
structure ClassLab (l : List ℕ) (K : ℕ) (c : ℕ → ℕ) : Prop where
  le : ∀ x ∈ l, isConf l x → c x ≤ K
  ne : l.Pairwise (fun x y => isConf l x → isConf l y → c x = c y →
        Nat.land (privH l x) (privH l y) = 0)
  cov : ∀ i U : ℕ, 1 ≤ i → i ≤ K →
        (∀ r, U.testBit r = true →
          ∃ x ∈ l, isConf l x ∧ c x = i ∧ (privH l x).testBit r = true) →
        ∀ q, (hull U).testBit q = true →
        ∃ y ∈ l, (rectW y).testBit q = true ∧ (isConf l y → 1 ≤ c y ∧ c y ≤ i)

/-- `ValidLab` (ClassPartA: labels on all words, cover by the classes `1..i` only) gives a
labelling in the sense of the rule. -/
theorem ValidLab.classLab {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (hnd : l.Nodup)
    (h : ValidLab l K c) : ClassLab l K c := by
  obtain ⟨h1, h2, h3, _⟩ := h
  refine ⟨fun x hx _ => h1 x hx, ?_, ?_⟩
  · have hnd' : l.Pairwise (fun x y => x ≠ y) := hnd
    exact List.Pairwise.imp_of_mem (fun hx hy hxy _ _ hc => h2 _ hx _ hy hxy hc) hnd'
  · intro i U hi1 _ hU q hq
    obtain ⟨y, hy, hc1, hc2, hb⟩ :=
      h3 i U hi1 (fun r hr => (hU r hr).imp (fun x hx => ⟨hx.1, hx.2.2⟩)) q hq
    exact ⟨y, hy, hb, fun _ => ⟨hc1, hc2⟩⟩

-- bits of the packed fields

theorem fld_tb (x i q : ℕ) :
    (fld x i).testBit q = (x.testBit (144 * i + q) && decide (q < 144)) := by
  unfold fld
  rw [tb_land, full_tb]
  show ((x >>> (144 * i)).testBit q && decide (q < 144)) = _
  rw [Nat.testBit_shiftRight]

theorem put_tb (x i v r : ℕ) :
    (put x i v).testBit r = (x.testBit r || (decide (144 * i ≤ r) && v.testBit (r - 144 * i))) := by
  unfold put
  rw [tb_lor]
  show (x.testBit r || (v <<< (144 * i)).testBit r) = _
  rw [Nat.testBit_shiftLeft]

theorem fld_lt (x i q : ℕ) (h : (fld x i).testBit q = true) : q < 144 := by
  rw [fld_tb, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem fld_zero (j q : ℕ) : (fld 0 j).testBit q = false := by
  rw [fld_tb, Nat.zero_testBit]
  rfl

theorem fld_put_same (x i v q : ℕ) (hv : ∀ r, v.testBit r = true → r < 144) :
    (fld (put x i v) i).testBit q = ((fld x i).testBit q || v.testBit q) := by
  rw [fld_tb, put_tb, fld_tb]
  have e : 144 * i + q - 144 * i = q := by omega
  have e2 : decide (144 * i ≤ 144 * i + q) = true := decide_eq_true (by omega)
  rw [e, e2]
  cases h : v.testBit q
  · simp
  · have e3 : decide (q < 144) = true := decide_eq_true (hv q h)
    rw [e3]
    simp

theorem fld_put_ne (x i j v q : ℕ) (hv : ∀ r, v.testBit r = true → r < 144) (hij : j ≠ i) :
    (fld (put x i v) j).testBit q = (fld x j).testBit q := by
  rw [fld_tb, put_tb, fld_tb]
  by_cases hq : q < 144
  · have e : (decide (144 * i ≤ 144 * j + q) && v.testBit (144 * j + q - 144 * i)) = false := by
      by_cases hle : 144 * i ≤ 144 * j + q
      · have hb : v.testBit (144 * j + q - 144 * i) = false := by
          cases hc : v.testBit (144 * j + q - 144 * i)
          · rfl
          · have := hv _ hc
            omega
        rw [hb]
        exact Bool.and_false _
      · rw [decide_eq_false hle]
        rfl
    rw [e, Bool.or_false]
  · rw [decide_eq_false hq, Bool.and_false, Bool.and_false]

theorem land_zero_tb (a b q : ℕ) (h : Nat.land a b = 0) (ha : a.testBit q = true)
    (hb : b.testBit q = true) : False := by
  have e := tb_land a b q
  rw [h, ha, hb, Nat.zero_testBit] at e
  exact Bool.noConfusion e

-- the three layers of the search

theorem chkA_true (bc hs cs K : ℕ)
    (G : ∀ i, 1 ≤ i → i ≤ K → ∀ q, (fld hs i).testBit q = true →
      bc.testBit q = true ∨ ∃ j, 1 ≤ j ∧ j ≤ i ∧ (fld cs j).testBit q = true) :
    ∀ n pre : ℕ, n ≤ K →
      (∀ j, 1 ≤ j → j + n ≤ K → ∀ q, (fld cs j).testBit q = true → pre.testBit q = true) →
      chkA bc hs cs K n pre = true := by
  intro n
  induction n with
  | zero => intro pre _ _; rfl
  | succ n ih =>
    intro pre hn hpre
    show (subM (fld hs (K - n)) (Nat.lor bc (Nat.lor pre (fld cs (K - n)))) &&
      chkA bc hs cs K n (Nat.lor pre (fld cs (K - n)))) = true
    rw [Bool.and_eq_true]
    constructor
    · have e : Nat.land (fld hs (K - n)) (Nat.lor bc (Nat.lor pre (fld cs (K - n)))) =
          fld hs (K - n) := by
        apply land_sub
        intro q hq
        rw [tb_lor, tb_lor]
        rcases G (K - n) (by omega) (by omega) q hq with h | ⟨j, hj1, hj2, hj⟩
        · rw [h]; rfl
        · by_cases hj' : j = K - n
          · subst hj'; rw [hj]; simp
          · rw [hpre j hj1 (by omega) q hj]; simp
      unfold subM
      rw [e]
      exact Nat.beq_refl _
    · apply ih _ (by omega)
      intro j hj1 hj2 q hq
      rw [tb_lor]
      by_cases hj' : j = K - n
      · subst hj'; rw [hq]; simp
      · rw [hpre j hj1 (by omega) q hq]; simp

theorem tryL_true (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs j : ℕ)
    (h1 : Nat.land (fld us j) h = 0)
    (h2 : chkA bc (put hs j (hull (Nat.lor (fld us j) h))) (put cs j a) K K 0 = true)
    (h3 : cont (put us j h) (put hs j (hull (Nat.lor (fld us j) h))) (put cs j a) = true) :
    ∀ n : ℕ, j ≤ K → K - j < n → tryL K bc a h cont us hs cs n = true := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ n ih =>
    intro hj hn
    show ((Nat.beq (Nat.land (fld us (K - n)) h) 0 &&
      (chkA bc (put hs (K - n) (hull (Nat.lor (fld us (K - n)) h)))
          (put cs (K - n) a) K K 0 &&
        cont (put us (K - n) h)
          (put hs (K - n) (hull (Nat.lor (fld us (K - n)) h)))
          (put cs (K - n) a))) ||
      tryL K bc a h cont us hs cs n) = true
    by_cases e : K - j = n
    · have e2 : K - n = j := by omega
      rw [e2, h1, h2, h3]
      rfl
    · rw [ih hj (by omega)]
      exact Bool.or_true _

theorem orA_tb (q : ℕ) : ∀ (rest : List (ℕ × ℕ)), ∀ p ∈ rest, (fld p.1 0).testBit q = true →
    (orA (rest.map Prod.fst)).testBit q = true := by
  intro rest
  induction rest with
  | nil => intro p hp; simp at hp
  | cons r rest ih =>
    intro p hp hb
    show (Nat.lor (fld r.1 0) (orA (rest.map Prod.fst))).testBit q = true
    rw [tb_lor]
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [hb]; rfl
    · rw [ih p hp hb]; exact Bool.or_true _

/-- invariant form: `rest` = items (with their labels) still to be placed, `M` = all items. -/
theorem go_inv (K base : ℕ) (M : ℕ × ℕ → Prop)
    (h2 : ∀ i, 1 ≤ i → i ≤ K → ∀ q,
      (∃ U : ℕ, (∀ r, U.testBit r = true → ∃ p, M p ∧ p.2 = i ∧ (fld p.1 1).testBit r = true) ∧
        (hull U).testBit q = true) →
      base.testBit q = true ∨ ∃ p, M p ∧ 1 ≤ p.2 ∧ p.2 ≤ i ∧ (fld p.1 0).testBit q = true) :
    ∀ (rest : List (ℕ × ℕ)) (us hs cs : ℕ),
      (∀ p ∈ rest, M p) → (∀ p ∈ rest, p.2 ≤ K) →
      rest.Pairwise (fun p r => p.2 = r.2 → Nat.land (fld p.1 1) (fld r.1 1) = 0) →
      (∀ r ∈ rest, ∀ q, (fld us r.2).testBit q = true → (fld r.1 1).testBit q = true → False) →
      (∀ j q, (fld us j).testBit q = true → ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit q = true) →
      (∀ j q, (fld hs j).testBit q = true →
        ∃ U : ℕ, (∀ r, U.testBit r = true → ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit r = true) ∧
          (hull U).testBit q = true) →
      (∀ p, M p → p ∈ rest ∨ ∀ q, (fld p.1 0).testBit q = true → (fld cs p.2).testBit q = true) →
      go K base (rest.map Prod.fst) us hs cs = true := by
  intro rest
  induction rest with
  | nil => intro us hs cs _ _ _ _ _ _ _; rfl
  | cons it rest ih =>
    intro us hs cs hM hK hP Ius Ius2 Ihs Ics
    show tryL K (Nat.lor base (orA (rest.map Prod.fst))) (fld it.1 0) (fld it.1 1)
      (go K base (rest.map Prod.fst)) us hs cs (Nat.succ K) = true
    have hit : it ∈ it :: rest := List.mem_cons_self
    have bh : ∀ r, (fld it.1 1).testBit r = true → r < 144 := fun r => fld_lt _ _ r
    have ba : ∀ r, (fld it.1 0).testBit r = true → r < 144 := fun r => fld_lt _ _ r
    have bH : ∀ r, (hull (Nat.lor (fld us it.2) (fld it.1 1))).testBit r = true → r < 144 :=
      fun r hr => (hull_spec _ r hr).1
    have Fus : ∀ j q, (fld (put us it.2 (fld it.1 1)) j).testBit q = true →
        ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit q = true := by
      intro j q hq
      by_cases hj : j = it.2
      · subst hj
        rw [fld_put_same _ _ _ _ bh, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact Ius2 _ q hq
        · exact ⟨it, hM it hit, rfl, hq⟩
      · rw [fld_put_ne _ _ _ _ _ bh hj] at hq
        exact Ius2 j q hq
    have Fhs : ∀ j q,
        (fld (put hs it.2 (hull (Nat.lor (fld us it.2) (fld it.1 1)))) j).testBit q = true →
        ∃ U : ℕ, (∀ r, U.testBit r = true → ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit r = true) ∧
          (hull U).testBit q = true := by
      intro j q hq
      by_cases hj : j = it.2
      · subst hj
        rw [fld_put_same _ _ _ _ bH, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact Ihs _ q hq
        · refine ⟨Nat.lor (fld us it.2) (fld it.1 1), ?_, hq⟩
          intro r hr
          rw [tb_lor, Bool.or_eq_true] at hr
          rcases hr with hr | hr
          · exact Ius2 _ r hr
          · exact ⟨it, hM it hit, rfl, hr⟩
      · rw [fld_put_ne _ _ _ _ _ bH hj] at hq
        exact Ihs j q hq
    have Fcs : ∀ p, M p → p ∈ rest ∨
        ∀ q, (fld p.1 0).testBit q = true →
          (fld (put cs it.2 (fld it.1 0)) p.2).testBit q = true := by
      intro p hp
      have key : (∀ q, (fld p.1 0).testBit q = true → (fld cs p.2).testBit q = true) →
          ∀ q, (fld p.1 0).testBit q = true →
            (fld (put cs it.2 (fld it.1 0)) p.2).testBit q = true := by
        intro hold q hq
        by_cases hj : p.2 = it.2
        · rw [hj, fld_put_same _ _ _ _ ba, ← hj, hold q hq]
          rfl
        · rw [fld_put_ne _ _ _ _ _ ba hj]
          exact hold q hq
      rcases Ics p hp with hin | hold
      · rcases List.mem_cons.mp hin with rfl | hin
        · right
          intro q hq
          rw [fld_put_same _ _ _ _ ba, hq]
          exact Bool.or_true _
        · exact Or.inl hin
      · exact Or.inr (key hold)
    have hP' := List.pairwise_cons.mp hP
    apply tryL_true K _ _ _ _ us hs cs it.2 ?_ ?_ ?_ (Nat.succ K) (hK it hit)
      (Nat.lt_succ_of_le (Nat.sub_le _ _))
    · exact land_disj _ _ (Ius it hit)
    · apply chkA_true _ _ _ _ ?_ K 0 (Nat.le_refl _)
      · intro j hj1 hj2; omega
      · intro i hi1 hi2 q hq
        rcases h2 i hi1 hi2 q (Fhs i q hq) with hb | ⟨p, hp, hp1, hp2, hpq⟩
        · left
          rw [tb_lor, hb]
          rfl
        · rcases Fcs p hp with hin | hc
          · left
            rw [tb_lor, orA_tb q rest p hin hpq]
            exact Bool.or_true _
          · exact Or.inr ⟨p.2, hp1, hp2, hc q hpq⟩
    · apply ih _ _ _ (fun p hp => hM p (List.mem_cons_of_mem _ hp))
        (fun p hp => hK p (List.mem_cons_of_mem _ hp)) hP'.2 ?_ Fus Fhs Fcs
      intro r hr q hq hrq
      by_cases hj : r.2 = it.2
      · rw [hj, fld_put_same _ _ _ _ bh, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · rw [← hj] at hq
          exact Ius r (List.mem_cons_of_mem _ hr) q hq hrq
        · exact land_zero_tb _ _ q (hP'.1 r hr hj.symm) hq hrq
      · rw [fld_put_ne _ _ _ _ _ bh hj] at hq
        exact Ius r (List.mem_cons_of_mem _ hr) q hq hrq

theorem perm_map_lift {α β : Type} (f : α → β) {l1 l2 : List β} (h : l1.Perm l2) :
    ∀ ps : List α, ps.map f = l1 → ∃ ps' : List α, ps'.Perm ps ∧ ps'.map f = l2 := by
  induction h with
  | nil => intro ps hps; exact ⟨ps, List.Perm.refl _, hps⟩
  | cons x _ ih =>
    intro ps hps
    rcases ps with _ | ⟨p, ps⟩
    · simp at hps
    · rw [List.map_cons, List.cons.injEq] at hps
      obtain ⟨qs, hq1, hq2⟩ := ih ps hps.2
      refine ⟨p :: qs, List.Perm.cons p hq1, ?_⟩
      rw [List.map_cons, hq2, hps.1]
  | swap x y l =>
    intro ps hps
    rcases ps with _ | ⟨p, _ | ⟨q, r⟩⟩
    · simp at hps
    · rw [List.map_cons, List.cons.injEq] at hps
      simp at hps
    · rw [List.map_cons, List.map_cons, List.cons.injEq, List.cons.injEq] at hps
      refine ⟨q :: p :: r, List.Perm.swap _ _ _, ?_⟩
      rw [List.map_cons, List.map_cons, hps.1, hps.2.1, hps.2.2]
  | trans _ _ ih1 ih2 =>
    intro ps hps
    obtain ⟨qs, a, b⟩ := ih1 ps hps
    obtain ⟨rs, c, d⟩ := ih2 qs b
    exact ⟨rs, c.trans a, d⟩

/-- `go` succeeds on any ordering of the items of a validly labelled item list `all`. -/
theorem go_complete (K base : ℕ) (all : List (ℕ × ℕ)) (its : List ℕ)
    (hperm : its.Perm (all.map Prod.fst))
    (hK : ∀ p ∈ all, p.2 ≤ K)
    (h1 : all.Pairwise (fun p r => p.2 = r.2 → Nat.land (fld p.1 1) (fld r.1 1) = 0))
    (h2 : ∀ i, 1 ≤ i → i ≤ K → ∀ q,
      (∃ U : ℕ, (∀ r, U.testBit r = true →
          ∃ p, p ∈ all ∧ p.2 = i ∧ (fld p.1 1).testBit r = true) ∧
        (hull U).testBit q = true) →
      base.testBit q = true ∨
        ∃ p, p ∈ all ∧ 1 ≤ p.2 ∧ p.2 ≤ i ∧ (fld p.1 0).testBit q = true) :
    go K base its 0 0 0 = true := by
  obtain ⟨ps, hps, hmap⟩ := perm_map_lift Prod.fst hperm.symm all rfl
  rw [← hmap]
  have hsym : ∀ {p r : ℕ × ℕ}, (p.2 = r.2 → Nat.land (fld p.1 1) (fld r.1 1) = 0) →
      (r.2 = p.2 → Nat.land (fld r.1 1) (fld p.1 1) = 0) := by
    intro p r h e
    have h' := h e.symm
    apply land_disj
    intro q ha hb
    exact land_zero_tb _ _ q h' hb ha
  apply go_inv K base (fun p => p ∈ all) h2 ps 0 0 0
  · exact fun p hp => hps.mem_iff.mp hp
  · exact fun p hp => hK p (hps.mem_iff.mp hp)
  · exact (hps.pairwise_iff hsym).mpr h1
  · intro r _ q hq
    rw [fld_zero] at hq
    exact Bool.noConfusion hq
  · intro j q hq
    rw [fld_zero] at hq
    exact Bool.noConfusion hq
  · intro j q hq
    rw [fld_zero] at hq
    exact Bool.noConfusion hq
  · exact fun p hp => Or.inl (hps.mem_iff.mpr hp)

-- the items of classP

theorem vs_eq (t t2 : ℕ) : ∀ l : List ℕ, vs t t2 (l.map rectW) =
    (l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
      (fun x => put (Nat.land (rectW x) full) 1 (priv t (rectW x))) := by
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    show cond (Nat.beq (Nat.land (priv t (rectW x)) t2) 0) (vs t t2 (l.map rectW))
      (put (Nat.land (rectW x) full) 1 (priv t (rectW x)) :: vs t t2 (l.map rectW)) = _
    rw [ih]
    cases hb : Nat.beq (Nat.land (priv t (rectW x)) t2) 0
    · rw [List.filter_cons_of_pos (by rw [hb]; rfl)]
      rfl
    · rw [List.filter_cons_of_neg (by rw [hb]; exact Bool.noConfusion)]
      rfl

theorem fcov_tb (t t2 q : ℕ) : ∀ as : List ℕ, ∀ a ∈ as,
    Nat.beq (Nat.land (priv t a) t2) 0 = true → a.testBit q = true →
    (fcov t t2 as).testBit q = true := by
  intro as
  induction as with
  | nil => intro a ha; simp at ha
  | cons b as ih =>
    intro a ha hb hq
    show (cond (Nat.beq (Nat.land (priv t b) t2) 0) (Nat.lor b (fcov t t2 as))
      (fcov t t2 as)).testBit q = true
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [hb]
      show (Nat.lor a (fcov t t2 as)).testBit q = true
      rw [tb_lor, hq]
      rfl
    · have := ih a ha hb hq
      cases Nat.beq (Nat.land (priv t b) t2) 0
      · exact this
      · show (Nat.lor b (fcov t t2 as)).testBit q = true
        rw [tb_lor, this]
        exact Bool.or_true _

theorem item_tb1 (a h q : ℕ) (hh : (fld (put (Nat.land a full) 1 h) 1).testBit q = true) :
    h.testBit q = true := by
  rw [fld_tb, put_tb, tb_land, full_tb] at hh
  have e : 144 * 1 + q - 144 * 1 = q := by omega
  have e1 : decide (144 * 1 + q < 144) = false := decide_eq_false (by omega)
  rw [e, e1, Bool.and_false, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at hh
  exact hh.1.2

theorem item_tb0 (a h q : ℕ) (hq : q < 144) (ha : a.testBit q = true) :
    (fld (put (Nat.land a full) 1 h) 0).testBit q = true := by
  rw [fld_tb, put_tb, tb_land, full_tb]
  have e : 144 * 0 + q = q := by omega
  rw [e, ha, decide_eq_true hq]
  rfl

theorem beq0_false {n : ℕ} (h : Nat.beq n 0 = false) : n ≠ 0 := by
  intro e
  rw [e] at h
  exact Bool.noConfusion h

theorem classP3_of_lab (K t t2 : ℕ) (l : List ℕ) (c : ℕ → ℕ)
    (hle : ∀ x ∈ l, Nat.land (priv t (rectW x)) t2 ≠ 0 → c x ≤ K)
    (hne : l.Pairwise (fun x y => Nat.land (priv t (rectW x)) t2 ≠ 0 →
      Nat.land (priv t (rectW y)) t2 ≠ 0 → c x = c y →
      Nat.land (priv t (rectW x)) (priv t (rectW y)) = 0))
    (hcov : ∀ i U : ℕ, 1 ≤ i → i ≤ K →
      (∀ r, U.testBit r = true → ∃ x ∈ l, Nat.land (priv t (rectW x)) t2 ≠ 0 ∧ c x = i ∧
        (priv t (rectW x)).testBit r = true) →
      ∀ q, (hull U).testBit q = true → ∃ y ∈ l, (rectW y).testBit q = true ∧
        (Nat.land (priv t (rectW y)) t2 ≠ 0 → 1 ≤ c y ∧ c y ≤ i)) :
    classP3 K t t2 (l.map rectW) = true := by
  have hmem : ∀ p : ℕ × ℕ,
      p ∈ (l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
        (fun x => (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)) →
      ∃ x ∈ l, Nat.land (priv t (rectW x)) t2 ≠ 0 ∧
        p = (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x) := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    refine ⟨x, hx1, ?_, rfl⟩
    apply beq0_false
    cases hb : Nat.beq (Nat.land (priv t (rectW x)) t2) 0
    · rfl
    · rw [hb] at hx2
      exact Bool.noConfusion hx2
  unfold classP3
  apply go_complete K _
    ((l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
      (fun x => (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)))
  · have e : ((l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
        (fun x => (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x))).map Prod.fst =
        vs t t2 (l.map rectW) := by
      rw [vs_eq, List.map_map]
      rfl
    rw [e]
    cases Nat.blt 1 K
    · exact List.Perm.refl _
    · exact sortD_perm _ _
  · intro p hp
    obtain ⟨x, hx, hc, rfl⟩ := hmem p hp
    exact hle x hx hc
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.filter _ hne)
    intro x y hx hy hxy hc
    have hx' := hmem _ (List.mem_map_of_mem (f := fun x =>
      (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)) hx)
    have hy' := hmem _ (List.mem_map_of_mem (f := fun x =>
      (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)) hy)
    obtain ⟨x', _, hcx, ex⟩ := hx'
    obtain ⟨y', _, hcy, ey⟩ := hy'
    have ex1 := congrArg Prod.fst ex
    have ey1 := congrArg Prod.fst ey
    have ex2 := congrArg Prod.snd ex
    have ey2 := congrArg Prod.snd ey
    have hcx' : Nat.land (priv t (rectW x)) t2 ≠ 0 := by
      have hx2 := (List.mem_filter.mp hx).2
      apply beq0_false
      cases hb : Nat.beq (Nat.land (priv t (rectW x)) t2) 0
      · rfl
      · rw [hb] at hx2
        exact Bool.noConfusion hx2
    have hcy' : Nat.land (priv t (rectW y)) t2 ≠ 0 := by
      have hy2 := (List.mem_filter.mp hy).2
      apply beq0_false
      cases hb : Nat.beq (Nat.land (priv t (rectW y)) t2) 0
      · rfl
      · rw [hb] at hy2
        exact Bool.noConfusion hy2
    have h0 := hxy hcx' hcy' hc
    apply land_disj
    intro q ha hb
    exact land_zero_tb _ _ q h0 (item_tb1 _ _ q ha) (item_tb1 _ _ q hb)
  · intro i hi1 hi2 q hq
    obtain ⟨U, hU, hUq⟩ := hq
    have hq144 : q < 144 := (hull_spec U q hUq).1
    obtain ⟨y, hy, hyq, hyc⟩ := hcov i U hi1 hi2 (by
      intro r hr
      obtain ⟨p, hp, hpi, hpr⟩ := hU r hr
      obtain ⟨x, hx, hc, rfl⟩ := hmem p hp
      exact ⟨x, hx, hc, hpi, item_tb1 _ _ r hpr⟩) q hUq
    cases hb : Nat.beq (Nat.land (priv t (rectW y)) t2) 0
    · right
      have hc := hyc (beq0_false hb)
      refine ⟨(put (Nat.land (rectW y) full) 1 (priv t (rectW y)), c y), ?_, hc.1, hc.2,
        item_tb0 _ _ q hq144 hyq⟩
      apply List.mem_map_of_mem
      apply List.mem_filter.mpr
      refine ⟨hy, ?_⟩
      rw [hb]
      rfl
    · left
      exact fcov_tb t t2 q _ (rectW y) (List.mem_map_of_mem hy) hb hyq

theorem classP_of_classLab (l : List ℕ) (k : ℕ) (c : ℕ → ℕ)
    (h : ClassLab l (Nat.sub (Nat.succ k) l.length) c) : classP l k = true :=
  classP3_of_lab _ _ _ l c h.le h.ne h.cov

theorem classP_of_validLab (l : List ℕ) (k : ℕ) (c : ℕ → ℕ) (hnd : l.Nodup)
    (h : ValidLab l (Nat.sub (Nat.succ k) l.length) c) : classP l k = true :=
  classP_of_classLab l k c (h.classLab hnd)

theorem classP'_of_validLab (l : List ℕ) (k : ℕ) (c : ℕ → ℕ) (hnd : l.Nodup)
    (h : ValidLab l (Nat.sub (Nat.succ k) l.length) c) : classP' l k = true := by
  rw [classP'_eq]
  exact classP_of_validLab l k c hnd h

/-- the checker's class rule is a sound pruning rule (with `reach_validLab` of ClassPartA). -/
theorem classP'_sound (m : Bool) : PruneOK m classP' := by
  intro l k hnd hR
  obtain ⟨c, hc⟩ := reach_validLab hnd hR
  exact classP'_of_validLab l k c hnd hc

-- SYMMETRY: the 4 row permutations induced by the automorphisms of the graph that fix {0,3}
-- (search/aut.json).  They permute bits 0..11 among themselves and bits 12..23 among themselves,
-- map `base12` onto itself (single base words are NOT fixed) and fix 4095.
-- Each one is an involution, written as a product of delta swaps (sym/mkperm.py).

/-- delta swap: exchanges bit `j` with bit `j + d` for every `j` in the mask `mk`. -/
def dsw (mk d x : ℕ) : ℕ :=
  Nat.xor (Nat.xor x (Nat.land (Nat.xor (Nat.shiftRight x d) x) mk))
    (Nat.shiftLeft (Nat.land (Nat.xor (Nat.shiftRight x d) x) mk) d)

/-- hand `f` the evaluated numeral of `x` (kernel: arguments are substituted unevaluated). -/
def letN (x : ℕ) (f : ℕ → ℕ) : ℕ := @Nat.rec (fun _ => ℕ) (f 0) (fun p _ => f (Nat.succ p)) x

theorem letN_eq (x : ℕ) (f : ℕ → ℕ) : letN x f = f x := by
  cases x <;> rfl

def sig1 (x : ℕ) : ℕ :=
  letN (dsw 32768 2 x) fun x => letN (dsw 192 3 x) fun x => letN (dsw 1 5 x) fun x =>
  letN (dsw 4 6 x) fun x => letN (dsw 65536 7 x) fun x => letN (dsw 16384 8 x) fun x => dsw 2 10 x

def sig2 (x : ℕ) : ℕ :=
  letN (dsw 584 1 x) fun x => letN (dsw 1 2 x) fun x => letN (dsw 16416 3 x) fun x =>
  letN (dsw 98304 7 x) fun x => dsw 12288 8 x

def sig3 (x : ℕ) : ℕ :=
  letN (dsw 16392 1 x) fun x => letN (dsw 128 2 x) fun x => letN (dsw 4 3 x) fun x =>
  letN (dsw 64 4 x) fun x => letN (dsw 131072 5 x) fun x => letN (dsw 12289 8 x) fun x => dsw 2 10 x

/-- `f` permutes the bits of a word, inside the blocks 0..11, 12..23 and 24.. -/
def BitPerm (f : ℕ → ℕ) : Prop :=
  ∃ p : ℕ → ℕ, (∀ j, ∃ i, p i = j) ∧ (∀ i, p i < 12 ↔ i < 12) ∧ (∀ i, p i < 24 ↔ i < 24) ∧
    ∀ x i, (f x).testBit i = x.testBit (p i)

theorem BitPerm.comp {f g : ℕ → ℕ} (hf : BitPerm f) (hg : BitPerm g) :
    BitPerm (fun x => f (g x)) := by
  obtain ⟨p, ps, p12, p24, pe⟩ := hf
  obtain ⟨q, qs, q12, q24, qe⟩ := hg
  refine ⟨fun i => q (p i), ?_, fun i => (q12 (p i)).trans (p12 i),
    fun i => (q24 (p i)).trans (p24 i), fun x i => by rw [pe, qe]⟩
  intro j
  obtain ⟨i, hi⟩ := qs j
  obtain ⟨i', hi'⟩ := ps i
  exact ⟨i', by show q (p i') = j; rw [hi', hi]⟩

/-- the bit permutation of `dsw mk d`. -/
def dpi (mk d i : ℕ) : ℕ :=
  if mk.testBit i = true then i + d else if d ≤ i ∧ mk.testBit (i - d) = true then i - d else i

theorem dpi_a (mk d i : ℕ) (h : mk.testBit i = true) : dpi mk d i = i + d := by
  simp only [dpi, h, ite_true]

theorem dpi_b (mk d i : ℕ) (h : mk.testBit i = false) (h2 : d ≤ i) (h3 : mk.testBit (i - d) = true) :
    dpi mk d i = i - d := by
  simp only [dpi, h, h2, h3, Bool.false_eq_true, ite_false, and_self, ite_true]

theorem dpi_c (mk d i : ℕ) (h : mk.testBit i = false) (h2 : ¬ (d ≤ i ∧ mk.testBit (i - d) = true)) :
    dpi mk d i = i := by
  simp only [dpi, h, h2, Bool.false_eq_true, ite_false]

theorem dsw_perm (mk d : ℕ) (h1 : mk < 16777216)
    (h2 : ∀ i, i < 24 → mk.testBit i = true →
      (i + d < 12 ∨ (12 ≤ i ∧ i + d < 24)) ∧ mk.testBit (i + d) = false) : BitPerm (dsw mk d) := by
  have hm : ∀ i, mk.testBit i = true → i < 24 := by
    intro i hi
    by_contra hc
    have h3 : mk < 2 ^ i :=
      lt_of_lt_of_le h1 (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hc)))
    rw [Nat.testBit_lt_two_pow h3] at hi
    exact Bool.noConfusion hi
  have key : ∀ i, mk.testBit i = true →
      (i + d < 12 ∨ (12 ≤ i ∧ i + d < 24)) ∧ mk.testBit (i + d) = false :=
    fun i hi => h2 i (hm i hi) hi
  have key2 : ∀ i, mk.testBit i = true → d ≤ i → mk.testBit (i - d) = false := by
    intro i hi hd
    cases hc : mk.testBit (i - d)
    · rfl
    · have h3 := (key (i - d) hc).2
      rw [Nat.sub_add_cancel hd, hi] at h3
      exact Bool.noConfusion h3
  -- the three cases of a position
  have cases3 : ∀ i, (mk.testBit i = true ∧ (d ≤ i → mk.testBit (i - d) = false)) ∨
      (mk.testBit i = false ∧ d ≤ i ∧ mk.testBit (i - d) = true) ∨
      (mk.testBit i = false ∧ ¬ (d ≤ i ∧ mk.testBit (i - d) = true)) := by
    intro i
    cases hi : mk.testBit i
    · by_cases hi2 : d ≤ i ∧ mk.testBit (i - d) = true
      · exact Or.inr (Or.inl ⟨rfl, hi2⟩)
      · exact Or.inr (Or.inr ⟨rfl, hi2⟩)
    · exact Or.inl ⟨rfl, key2 i hi⟩
  refine ⟨dpi mk d, ?_, ?_, ?_, ?_⟩
  · intro j
    rcases cases3 j with ⟨hj, _⟩ | ⟨hj, hd, hj2⟩ | ⟨hj, hj2⟩
    · refine ⟨j + d, ?_⟩
      rw [dpi_b mk d (j + d) (key j hj).2 (Nat.le_add_left d j) (by rw [Nat.add_sub_cancel]; exact hj),
        Nat.add_sub_cancel]
    · refine ⟨j - d, ?_⟩
      rw [dpi_a mk d (j - d) hj2, Nat.sub_add_cancel hd]
    · exact ⟨j, dpi_c mk d j hj hj2⟩
  · intro i
    rcases cases3 i with ⟨hi, _⟩ | ⟨hi, hd, hi2⟩ | ⟨hi, hi2⟩
    · rw [dpi_a mk d i hi]
      have h3 := (key i hi).1
      omega
    · rw [dpi_b mk d i hi hd hi2]
      have h3 := (key (i - d) hi2).1
      omega
    · rw [dpi_c mk d i hi hi2]
  · intro i
    rcases cases3 i with ⟨hi, _⟩ | ⟨hi, hd, hi2⟩ | ⟨hi, hi2⟩
    · rw [dpi_a mk d i hi]
      have h3 := (key i hi).1
      omega
    · rw [dpi_b mk d i hi hd hi2]
      have h3 := (key (i - d) hi2).1
      omega
    · rw [dpi_c mk d i hi hi2]
  · intro x i
    show ((x ^^^ ((x >>> d ^^^ x) &&& mk)) ^^^ (((x >>> d ^^^ x) &&& mk) <<< d)).testBit i =
      x.testBit (dpi mk d i)
    rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight]
    rcases cases3 i with ⟨hi, hi2⟩ | ⟨hi, hd, hi2⟩ | ⟨hi, hi2⟩
    · rw [dpi_a mk d i hi, hi, Nat.add_comm d i]
      by_cases hd : d ≤ i
      · rw [hi2 hd]
        cases x.testBit i <;> cases x.testBit (i + d) <;> simp
      · have e : decide (i ≥ d) = false := by simpa using hd
        rw [e]
        cases x.testBit i <;> cases x.testBit (i + d) <;> simp
    · have e : decide (i ≥ d) = true := by simpa using hd
      rw [dpi_b mk d i hi hd hi2, hi, hi2, e, Nat.add_sub_cancel' hd]
      cases x.testBit i <;> cases x.testBit (i - d) <;> simp
    · rw [dpi_c mk d i hi hi2, hi]
      by_cases hd : d ≤ i
      · have h3 : mk.testBit (i - d) = false := by
          cases hc : mk.testBit (i - d)
          · rfl
          · exact absurd ⟨hd, hc⟩ hi2
        rw [h3]; simp
      · have e : decide (i ≥ d) = false := by simpa using hd
        rw [e]; simp

theorem BitPerm.and {f : ℕ → ℕ} (hf : BitPerm f) (a b : ℕ) : f (a &&& b) = f a &&& f b := by
  obtain ⟨p, _, _, _, pe⟩ := hf
  apply Nat.eq_of_testBit_eq
  intro i
  rw [pe, Nat.testBit_and, Nat.testBit_and, pe, pe]

theorem BitPerm.or {f : ℕ → ℕ} (hf : BitPerm f) (a b : ℕ) : f (a ||| b) = f a ||| f b := by
  obtain ⟨p, _, _, _, pe⟩ := hf
  apply Nat.eq_of_testBit_eq
  intro i
  rw [pe, Nat.testBit_or, Nat.testBit_or, pe, pe]

theorem BitPerm.xor {f : ℕ → ℕ} (hf : BitPerm f) (a b : ℕ) : f (a ^^^ b) = f a ^^^ f b := by
  obtain ⟨p, _, _, _, pe⟩ := hf
  apply Nat.eq_of_testBit_eq
  intro i
  rw [pe, Nat.testBit_xor, Nat.testBit_xor, pe, pe]

theorem BitPerm.inj {f : ℕ → ℕ} (hf : BitPerm f) {a b : ℕ} (h : f a = f b) : a = b := by
  obtain ⟨p, ps, _, _, pe⟩ := hf
  apply Nat.eq_of_testBit_eq
  intro j
  obtain ⟨i, rfl⟩ := ps j
  rw [← pe, ← pe, h]

theorem BitPerm.zero {f : ℕ → ℕ} (hf : BitPerm f) : f 0 = 0 := by
  obtain ⟨p, _, _, _, pe⟩ := hf
  apply Nat.eq_of_testBit_eq
  intro i
  rw [pe, Nat.zero_testBit, Nat.zero_testBit]

theorem BitPerm.target {f : ℕ → ℕ} (hf : BitPerm f) : f 4095 = 4095 := by
  obtain ⟨p, _, p12, _, pe⟩ := hf
  apply Nat.eq_of_testBit_eq
  intro i
  rw [pe, tb4095, tb4095, decide_eq_decide]
  exact p12 i

theorem tbOnes (i : ℕ) : (16777215 : ℕ).testBit i = decide (i < 24) := by
  have e : (16777215 : ℕ) = 2 ^ 24 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]

theorem BitPerm.ones {f : ℕ → ℕ} (hf : BitPerm f) : f 16777215 = 16777215 := by
  obtain ⟨p, _, _, p24, pe⟩ := hf
  apply Nat.eq_of_testBit_eq
  intro i
  rw [pe, tbOnes, tbOnes, decide_eq_decide]
  exact p24 i

theorem BitPerm.hi {f : ℕ → ℕ} (hf : BitPerm f) : f 16773120 = 16773120 := by
  have e : (16773120 : ℕ) = 16777215 ^^^ 4095 := by decide
  rw [e, hf.xor, hf.ones, hf.target]

theorem lt24_iff (x : ℕ) : x < 16777216 ↔ ∀ i, 24 ≤ i → x.testBit i = false := by
  have e : (16777216 : ℕ) = 2 ^ 24 := by norm_num
  rw [e]
  constructor
  · intro h i hi
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hi))
  · intro h
    exact Nat.lt_pow_two_of_testBit x h

theorem BitPerm.lt {f : ℕ → ℕ} (hf : BitPerm f) (x : ℕ) : f x < 16777216 ↔ x < 16777216 := by
  obtain ⟨p, ps, _, p24, pe⟩ := hf
  rw [lt24_iff, lt24_iff]
  constructor
  · intro h j hj
    obtain ⟨i, rfl⟩ := ps j
    rw [← pe]
    refine h i ?_
    by_contra hc
    have := (p24 i).mpr (not_le.mp hc)
    omega
  · intro h i hi
    rw [pe]
    refine h (p i) ?_
    by_contra hc
    have := (p24 i).mp (not_le.mp hc)
    omega

theorem sub_xor (d : ℕ) (h : d < 16777216) : 16777215 - d = 16777215 ^^^ d := by
  have e : 16777215 - d = 2 ^ 24 - (d + 1) := by omega
  have h' : d < 2 ^ 24 := by omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [e, Nat.testBit_two_pow_sub_succ h', Nat.testBit_xor, tbOnes]
  by_cases hi : i < 24
  · simp [hi]
  · have h3 : d.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h' (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi)))
    simp [hi, h3]

theorem BitPerm.sub {f : ℕ → ℕ} (hf : BitPerm f) (d : ℕ) : f (16777215 - d) = 16777215 - f d := by
  by_cases h : d < 16777216
  · rw [sub_xor d h, sub_xor (f d) ((hf.lt d).mpr h), hf.xor, hf.ones]
  · have h2 : ¬ f d < 16777216 := fun hc => h ((hf.lt d).mp hc)
    have e1 : 16777215 - d = 0 := by omega
    have e2 : 16777215 - f d = 0 := by omega
    rw [e1, e2, hf.zero]

theorem BitPerm.beq {f : ℕ → ℕ} (hf : BitPerm f) (a b : ℕ) : Nat.beq (f a) (f b) = Nat.beq a b := by
  by_cases h : a = b
  · rw [h, Nat.beq_refl, Nat.beq_refl]
  · rw [(beq_false_iff a b).mpr h, (beq_false_iff (f a) (f b)).mpr (fun e => h (hf.inj e))]

theorem BitPerm.beq0 {f : ℕ → ℕ} (hf : BitPerm f) (a : ℕ) : Nat.beq (f a) 0 = Nat.beq a 0 := by
  have := hf.beq a 0
  rwa [hf.zero] at this

theorem BitPerm.domN {f : ℕ → ℕ} (hf : BitPerm f) (w d : ℕ) : domN (f w) (f d) = domN w d := by
  have e1 : Nat.land (Nat.land (f w) 4095) (Nat.sub 16777215 (f d)) =
      f (Nat.land (Nat.land w 4095) (Nat.sub 16777215 d)) := by
    show (f w &&& 4095) &&& (16777215 - f d) = f ((w &&& 4095) &&& (16777215 - d))
    rw [hf.and, hf.and, hf.target, hf.sub]
  have e2 : Nat.land (Nat.land (f d) (Nat.sub 16777215 (f w))) 16773120 =
      f (Nat.land (Nat.land d (Nat.sub 16777215 w)) 16773120) := by
    show (f d &&& (16777215 - f w)) &&& 16773120 = f ((d &&& (16777215 - w)) &&& 16773120)
    rw [hf.and, hf.and, hf.hi, hf.sub]
  unfold _root_.PEqualNP.Outside.L_meta_3420.domN
  rw [e1, e2, hf.beq0, hf.beq0]

theorem BitPerm.blk {f : ℕ → ℕ} (hf : BitPerm f) (m : Bool) (w d : ℕ) :
    blk m (f w) (f d) = blk m w d := by
  cases m
  · exact hf.beq w d
  · exact hf.domN w d

/-- `f` maps `base12` onto itself. -/
def BaseOK (f : ℕ → ℕ) : Prop := ∀ d ∈ base12, ∃ d' ∈ base12, f d' = d

/-- INVARIANCE of reachability under a block-preserving bit permutation that maps `base12`
onto itself (both side conditions: dominance `m = true` and equality `m = false`). -/
theorem Reach.image {f : ℕ → ℕ} (hf : BitPerm f) (hb : BaseOK f) {m : Bool} {D : Finset ℕ} {k : ℕ}
    (h : Reach m D k) : Reach m (D.image f) k := by
  induction h with
  | done k =>
    rw [Finset.image_singleton, hf.target]
    exact Reach.done k
  | step D k u v w ka kb hu hv hw hd hbase _ ih =>
    have hfil : (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))).image f =
        insert (f w) ((D.image f).filter (fun x => (ka = true ∨ x ≠ f u) ∧ (kb = true ∨ x ≠ f v))) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨x, hx | ⟨hxD, h1, h2⟩, rfl⟩
        · exact Or.inl (by rw [hx])
        · exact Or.inr ⟨⟨x, hxD, rfl⟩, h1.imp_right (fun h e => h (hf.inj e)),
            h2.imp_right (fun h e => h (hf.inj e))⟩
      · rintro (rfl | ⟨⟨x, hxD, rfl⟩, h1, h2⟩)
        · exact ⟨w, Or.inl rfl, rfl⟩
        · exact ⟨x, Or.inr ⟨hxD, h1.imp_right (fun h e => h (by rw [e])),
            h2.imp_right (fun h e => h (by rw [e]))⟩, rfl⟩
    rw [hfil] at ih
    refine Reach.step (D.image f) k (f u) (f v) (f w) ka kb (Finset.mem_image_of_mem f hu)
      (Finset.mem_image_of_mem f hv) ?_ ?_ ?_ ih
    · rcases hw with hw | hw
      · exact Or.inl (by rw [hw, hf.and])
      · exact Or.inr (by rw [hw, hf.or])
    · intro d hdm
      obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hdm
      rw [hf.blk]
      exact hd d' hd'
    · intro d hdm
      obtain ⟨d', hd', rfl⟩ := hb d hdm
      rw [hf.blk]
      exact hbase d' hd'

theorem sig1_perm : BitPerm sig1 := by
  have e : sig1 = fun x => dsw 2 10 (dsw 16384 8 (dsw 65536 7 (dsw 4 6 (dsw 1 5 (dsw 192 3 (dsw 32768 2 x)))))) := by
    funext x; simp only [sig1, letN_eq]
  rw [e]
  exact (dsw_perm 2 10 (by decide) (by decide)).comp ((dsw_perm 16384 8 (by decide) (by decide)).comp
    ((dsw_perm 65536 7 (by decide) (by decide)).comp ((dsw_perm 4 6 (by decide) (by decide)).comp
    ((dsw_perm 1 5 (by decide) (by decide)).comp ((dsw_perm 192 3 (by decide) (by decide)).comp
    (dsw_perm 32768 2 (by decide) (by decide)))))))

theorem sig2_perm : BitPerm sig2 := by
  have e : sig2 = fun x => dsw 12288 8 (dsw 98304 7 (dsw 16416 3 (dsw 1 2 (dsw 584 1 x)))) := by
    funext x; simp only [sig2, letN_eq]
  rw [e]
  exact (dsw_perm 12288 8 (by decide) (by decide)).comp ((dsw_perm 98304 7 (by decide) (by decide)).comp
    ((dsw_perm 16416 3 (by decide) (by decide)).comp ((dsw_perm 1 2 (by decide) (by decide)).comp
    (dsw_perm 584 1 (by decide) (by decide)))))

theorem sig3_perm : BitPerm sig3 := by
  have e : sig3 = fun x => dsw 2 10 (dsw 12289 8 (dsw 131072 5 (dsw 64 4 (dsw 4 3 (dsw 128 2 (dsw 16392 1 x)))))) := by
    funext x; simp only [sig3, letN_eq]
  rw [e]
  exact (dsw_perm 2 10 (by decide) (by decide)).comp ((dsw_perm 12289 8 (by decide) (by decide)).comp
    ((dsw_perm 131072 5 (by decide) (by decide)).comp ((dsw_perm 64 4 (by decide) (by decide)).comp
    ((dsw_perm 4 3 (by decide) (by decide)).comp ((dsw_perm 128 2 (by decide) (by decide)).comp
    (dsw_perm 16392 1 (by decide) (by decide)))))))

theorem sig1_base : BaseOK sig1 := by unfold BaseOK; decide +kernel
theorem sig2_base : BaseOK sig2 := by unfold BaseOK; decide +kernel
theorem sig3_base : BaseOK sig3 := by unfold BaseOK; decide +kernel

-- the checker with symmetric lookup: a child is closed when one of its 3 non-trivial images
-- (as a sorted list) is in the next table.  It enters through the pruning hook, AFTER the
-- plain lookup and the rule `P`, so the images are only computed for children that pass `P`.

def map' (f : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun a _ ih => f a :: ih) l

theorem map'_eq (f : ℕ → ℕ) (l : List ℕ) : map' f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => show f a :: map' f l = _; rw [ih]; rfl

def sort' (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun a _ ih => ins' a ih) l

theorem sort'_perm (l : List ℕ) : (sort' l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih =>
    show (ins' a (sort' l)).Perm (a :: l)
    rw [ins'_eq]
    exact (ins_perm a _).trans (List.Perm.cons a ih)

/-- the sorted image of `l` under `f` is in the table. -/
noncomputable def symHas1 (f : ℕ → ℕ) (prev : Tree) (l : List ℕ) : Bool :=
  forceL (map' f l) (fun l1 => forceL (sort' l1) (has' prev))

theorem symHas1_sound {m : Bool} {f : ℕ → ℕ} {prev : Tree} {k : ℕ} {l : List ℕ} (hf : BitPerm f)
    (hb : BaseOK f) (hinv : Inv m prev k) (h : symHas1 f prev l = true) : ¬ Reach m l.toFinset k := by
  intro hR
  unfold symHas1 at h
  rw [forceL_eq, forceL_eq, has'_eq, map'_eq] at h
  have h2 := hinv _ h
  have e : (sort' (l.map f)).toFinset = l.toFinset.image f := by
    rw [List.toFinset_eq_of_perm _ _ (sort'_perm _)]
    ext y
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
  rw [e] at h2
  exact h2 (hR.image hf hb)

noncomputable def symHas (prev : Tree) (l : List ℕ) : Bool :=
  bor (symHas1 sig1 prev l) (bor (symHas1 sig2 prev l) (symHas1 sig3 prev l))

theorem symHas_sound {m : Bool} {prev : Tree} {k : ℕ} {l : List ℕ}
    (hinv : Inv m prev k) (h : symHas prev l = true) : ¬ Reach m l.toFinset k := by
  unfold symHas at h
  rw [bor_eq, bor_eq] at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h | h
  · exact symHas1_sound sig1_perm sig1_base hinv h
  · exact symHas1_sound sig2_perm sig2_base hinv h
  · exact symHas1_sound sig3_perm sig3_base hinv h

/-- pruning rule `P` extended by the symmetric lookup in the table `prev` of level `k0`. -/
noncomputable def symP (P : List ℕ → ℕ → Bool) (prev : Tree) (k0 : ℕ) (l : List ℕ) (k : ℕ) : Bool :=
  band (P l k) (bnot (band (Nat.beq k k0) (symHas prev l)))

theorem symP_ok {m : Bool} {P : List ℕ → ℕ → Bool} {prev : Tree} {k0 : ℕ}
    (hP : PruneOK m P) (hinv : Inv m prev k0) : PruneOK m (symP P prev k0) := by
  intro l k hnd hR
  unfold symP
  rw [band_eq, bnot_eq, band_eq, hP l k hnd hR]
  cases hk : Nat.beq k k0
  · rfl
  · have e : k = k0 := Nat.eq_of_beq_eq_true hk
    subst e
    cases hs : symHas prev l
    · rfl
    · exact absurd hR (symHas_sound hinv hs)

/-- one level of the symmetry-reduced table. -/
theorem level_sym {m : Bool} {P : List ℕ → ℕ → Bool} {prev T : Tree} {k : ℕ}
    (hP : PruneOK m P) (hinv : Inv m prev k)
    (h : tall (expFast m (symP P prev k) prev k) T = true) : Inv m T (k + 1) :=
  level_fast (symP_ok hP hinv) hinv h

/-- start states: closed directly or through a symmetric image. -/
noncomputable def closedS (prev : Tree) (k : ℕ) (l : List ℕ) : Bool :=
  bor (closed prev k l) (symHas prev l)

theorem start_sym {m : Bool} {prev : Tree} {n : ℕ} (hinv : Inv m prev n)
    (h : subsAll base10 (closedS prev n) = true) : NoStart m n := by
  intro L hL
  have hs : (base10.filter (fun x => decide (x ∈ L))).Sublist base10 := List.filter_sublist
  have he : (base10.filter (fun x => decide (x ∈ L))).toFinset = L := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hL x h, h⟩⟩
  have hnd : (base10.filter (fun x => decide (x ∈ L))).Nodup := List.Nodup.sublist hs (by decide)
  have h2 := subsAll_sub base10 _ h _ hs
  unfold closedS at h2
  rw [bor_eq, Bool.or_eq_true] at h2
  rw [← he]
  rcases h2 with h2 | h2
  · exact closed_sound hnd hinv h2
  · exact symHas_sound hinv h2



-- the cover check `chkA'` of all labels `1 .. K` at once: field `i` (bits `144 i ..`) holds
-- label `i`; prefix unions by shifted copies.

theorem subM_iff (h c : ℕ) : subM h c = true ↔ ∀ q, h.testBit q = true → c.testBit q = true := by
  unfold subM
  constructor
  · intro e q hq
    have e' : Nat.land h c = h := Nat.eq_of_beq_eq_true e
    have := tb_land h c q
    rw [e', hq] at this
    cases hc : c.testBit q
    · rw [hc] at this; exact absurd this (by decide)
    · rfl
  · intro H
    rw [land_sub h c H]
    exact Nat.beq_refl h

theorem chkA'_iff (bc hs cs K : ℕ) : ∀ n, n ≤ K → ∀ pre : ℕ,
    chkA' bc hs cs K n pre = true ↔ ∀ i, K - n < i → i ≤ K → ∀ q,
      (fld hs i).testBit q = true → bc.testBit q = true ∨ pre.testBit q = true ∨
        ∃ j, K - n < j ∧ j ≤ i ∧ (fld cs j).testBit q = true := by
  intro n
  induction n with
  | zero =>
    intro _ pre
    constructor
    · intro _ i h1 h2; omega
    · intro _; rfl
  | succ n ih =>
    intro hn pre
    show band (subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))))
      (chkA' bc hs cs K n (Nat.lor pre (fld cs (Nat.sub K n)))) = true ↔ _
    rw [band_eq, Bool.and_eq_true, ih (by omega), subM_iff]
    simp only [tb_lor, Bool.or_eq_true]
    have eL : Nat.sub K n = K - n := rfl
    rw [eL]
    constructor
    · rintro ⟨h1, h2⟩ i hi1 hi2 q hq
      by_cases hiL : i = K - n
      · subst hiL
        rcases h1 q hq with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨K - n, by omega, le_refl _, h⟩)
      · rcases h2 i (by omega) hi2 q hq with h | (h | h) | ⟨j, hj1, hj2, hj⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨K - n, by omega, by omega, h⟩)
        · exact Or.inr (Or.inr ⟨j, by omega, hj2, hj⟩)
    · intro H
      refine ⟨fun q hq => ?_, fun i hi1 hi2 q hq => ?_⟩
      · rcases H (K - n) (by omega) (by omega) q hq with h | h | ⟨j, hj1, hj2, hj⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · have : j = K - n := by omega
          subst this
          exact Or.inr (Or.inr hj)
      · rcases H i (by omega) hi2 q hq with h | h | ⟨j, hj1, hj2, hj⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inl h))
        · by_cases hjL : j = K - n
          · subst hjL
            exact Or.inr (Or.inl (Or.inr hj))
          · exact Or.inr (Or.inr ⟨j, by omega, hj2, hj⟩)

theorem orSL_step {Z Y : ℕ} {P : ℕ → Prop} (s : ℕ)
    (h : ∀ q, Z.testBit q = true ↔ ∃ i, P i ∧ i ≤ q ∧ Y.testBit (q - i) = true) (q : ℕ) :
    (orSL Z s).testBit q = true ↔
      ∃ i, (P i ∨ (s ≤ i ∧ P (i - s))) ∧ i ≤ q ∧ Y.testBit (q - i) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, h, h]
  constructor
  · rintro (⟨i, hi, hq, hx⟩ | ⟨hs, i, hi, hq, hx⟩)
    · exact ⟨i, Or.inl hi, hq, hx⟩
    · refine ⟨s + i, Or.inr ⟨by omega, by simpa using hi⟩, by omega, ?_⟩
      rwa [show q - (s + i) = q - s - i by omega]
  · rintro ⟨i, hi | ⟨hs, hi⟩, hq, hx⟩
    · exact Or.inl ⟨i, hi, hq, hx⟩
    · exact Or.inr ⟨by omega, i - s, hi, by omega, by rwa [show q - s - (i - s) = q - i by omega]⟩

theorem tbL_base (Y q : ℕ) : Y.testBit q = true ↔ ∃ i, i = 0 ∧ i ≤ q ∧ Y.testBit (q - i) = true :=
  ⟨fun h => ⟨0, rfl, by omega, by simpa using h⟩, fun ⟨i, hi, _, h⟩ => by subst hi; simpa using h⟩

/-- copies of field `i` into the fields `i .. i + 15`. -/
def spr (x : ℕ) : ℕ := orSL (orSL (orSL (orSL x 144) 288) 576) 1152

theorem spr_tb (x p : ℕ) : (spr x).testBit p = true ↔
    ∃ d, (d % 144 = 0 ∧ d ≤ 2160) ∧ d ≤ p ∧ x.testBit (p - d) = true := by
  unfold spr
  rw [orSL_step 1152 (orSL_step 576 (orSL_step 288 (orSL_step 144 (tbL_base x))))]
  exact exists_congr fun d => and_congr_left' (by omega)

/-- all-ones in the fields `1 .. K`. -/
def repF (K : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ) 0 (fun n ih => Nat.lor ih (Nat.shiftLeft full (Nat.mul 144 (Nat.succ n)))) K

theorem repF_tb (K p : ℕ) : (repF K).testBit p = true ↔ 144 ≤ p ∧ p < 144 * (K + 1) := by
  induction K with
  | zero =>
    show (0 : ℕ).testBit p = true ↔ _
    rw [Nat.zero_testBit]
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; omega
  | succ n ih =>
    show (Nat.lor (repF n) (Nat.shiftLeft full (Nat.mul 144 (Nat.succ n)))).testBit p = true ↔ _
    have e : (Nat.shiftLeft full (Nat.mul 144 (Nat.succ n))).testBit p =
        (decide (p ≥ 144 * (n + 1)) && full.testBit (p - 144 * (n + 1))) := by
      show (full <<< (144 * (n + 1))).testBit p = _
      rw [Nat.testBit_shiftLeft]
    rw [tb_lor, Bool.or_eq_true, ih, e, full_tb, Bool.and_eq_true, decide_eq_true_eq,
      decide_eq_true_eq]
    constructor
    · intro h; omega
    · intro h; omega

/-- `chkA' bc hs cs K K 0` for `1 < K < 16`, by whole-number operations. -/
def chkS (bc hs cs K : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) (chkA' bc hs cs K K 0)
    ((fun MK => Nat.beq (Nat.land (Nat.land hs MK)
        (Nat.xor (Nat.lor (Nat.land (spr (Nat.land bc full)) MK) (spr (Nat.land cs MK))) MK)) 0)
      (repF K))
    (band (Nat.blt 1 K) (Nat.blt K 16))

theorem chkS_eq (bc hs cs K : ℕ) : chkS bc hs cs K = chkA' bc hs cs K K 0 := by
  unfold chkS
  cases hK : band (Nat.blt 1 K) (Nat.blt K 16)
  · rfl
  · rw [band_eq, Bool.and_eq_true] at hK
    have hK' : K < 16 := by
      have h := hK.2
      simp only [Nat.blt_eq] at h
      exact h
    show Nat.beq (Nat.land (Nat.land hs (repF K))
        (Nat.xor (Nat.lor (Nat.land (spr (Nat.land bc full)) (repF K)) (spr (Nat.land cs (repF K))))
          (repF K))) 0 = chkA' bc hs cs K K 0
    apply Bool.eq_iff_iff.mpr
    rw [chkA'_iff bc hs cs K K le_rfl 0]
    have bits : ∀ p, (Nat.land (Nat.land hs (repF K))
        (Nat.xor (Nat.lor (Nat.land (spr (Nat.land bc full)) (repF K)) (spr (Nat.land cs (repF K))))
          (repF K))).testBit p = true ↔
        (hs.testBit p = true ∧ (144 ≤ p ∧ p < 144 * (K + 1))) ∧
          ¬ (bc.testBit (p % 144) = true ∨
            ∃ j, 1 ≤ j ∧ j ≤ p / 144 ∧ cs.testBit (144 * j + p % 144) = true) := by
      intro p
      rw [tb_land, tb_land, tb_xor, tb_lor, tb_land, Bool.and_eq_true, Bool.and_eq_true]
      rw [← repF_tb K p]
      cases hm : (repF K).testBit p
      · simp
      · rw [repF_tb] at hm
        have hb : (spr (Nat.land bc full)).testBit p = bc.testBit (p % 144) := by
          apply Bool.eq_iff_iff.mpr
          rw [spr_tb]
          constructor
          · rintro ⟨d, ⟨hd1, hd2⟩, hd3, hx⟩
            rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hx
            rw [show p % 144 = p - d by omega]
            exact hx.1
          · intro h
            refine ⟨p - p % 144, ⟨by omega, by omega⟩, by omega, ?_⟩
            rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by rwa [show p - (p - p % 144) = p % 144 by omega], by omega⟩
        have hc : (spr (Nat.land cs (repF K))).testBit p = true ↔
            ∃ j, 1 ≤ j ∧ j ≤ p / 144 ∧ cs.testBit (144 * j + p % 144) = true := by
          rw [spr_tb]
          constructor
          · rintro ⟨d, ⟨hd1, hd2⟩, hd3, hx⟩
            rw [tb_land, Bool.and_eq_true, repF_tb] at hx
            refine ⟨(p - d) / 144, by omega, by omega, ?_⟩
            rw [show 144 * ((p - d) / 144) + p % 144 = p - d by omega]
            exact hx.1
          · rintro ⟨j, hj1, hj2, hx⟩
            refine ⟨p - (144 * j + p % 144), ⟨by omega, by omega⟩, by omega, ?_⟩
            rw [tb_land, Bool.and_eq_true, repF_tb, show p - (p - (144 * j + p % 144)) =
              144 * j + p % 144 by omega]
            exact ⟨hx, by omega, by omega⟩
        rw [hb]
        cases h1 : hs.testBit p <;> cases h2 : bc.testBit (p % 144) <;>
          cases h3 : (spr (Nat.land cs (repF K))).testBit p <;> simp_all
    constructor
    · intro H i hi1 hi2 q hq
      rw [fld_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
      have e0 := Nat.eq_of_beq_eq_true H
      have hp := (bits (144 * i + q)).not.mp (by rw [e0, Nat.zero_testBit]; decide)
      have hq1 : (144 * i + q) % 144 = q := by omega
      have hq2 : (144 * i + q) / 144 = i := by omega
      rw [hq1, hq2] at hp
      by_contra hn
      apply hp
      refine ⟨⟨hq.1, by omega, by omega⟩, ?_⟩
      rintro (h | ⟨j, hj1, hj2, hj⟩)
      · exact hn (Or.inl h)
      · refine hn (Or.inr (Or.inr ⟨j, by omega, hj2, ?_⟩))
        rw [fld_tb, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hj, hq.2⟩
    · intro H
      have hz : Nat.land (Nat.land hs (repF K))
          (Nat.xor (Nat.lor (Nat.land (spr (Nat.land bc full)) (repF K))
            (spr (Nat.land cs (repF K)))) (repF K)) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro p
        rw [Nat.zero_testBit]
        cases hx : (Nat.land (Nat.land hs (repF K))
          (Nat.xor (Nat.lor (Nat.land (spr (Nat.land bc full)) (repF K))
            (spr (Nat.land cs (repF K)))) (repF K))).testBit p
        · rfl
        · obtain ⟨⟨hh, hp1, hp2⟩, hn⟩ := (bits p).mp hx
          exfalso
          apply hn
          have hfl : (fld hs (p / 144)).testBit (p % 144) = true := by
            rw [fld_tb, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by rwa [show 144 * (p / 144) + p % 144 = p by omega], Nat.mod_lt _ (by norm_num)⟩
          rcases H (p / 144) (by omega) (by omega) (p % 144) hfl with h | h | ⟨j, hj1, hj2, hj⟩
          · exact Or.inl h
          · rw [Nat.zero_testBit] at h; exact absurd h (by decide)
          · rw [fld_tb, Bool.and_eq_true] at hj
            exact Or.inr ⟨j, by omega, hj2, hj.1⟩
      rw [hz]
      rfl

/-- `tryL'` with the whole-number cover check. -/
def tryS (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs n : ℕ) : Bool :=
  @Nat.rec (fun _ => Bool) false
    (fun n ih => bor
      (band (Nat.beq (Nat.land (fld us (Nat.sub K n)) h) 0)
        (band (chkS bc (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a) K)
          (cont (put us (Nat.sub K n) h)
            (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a))))
      ih) n

theorem tryS_eq (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs n : ℕ) :
    tryS K bc a h cont us hs cs n = tryL' K bc a h cont us hs cs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show bor (band _ (band (chkS _ _ _ K) _)) (tryS K bc a h cont us hs cs n) =
      bor (band _ (band (chkA' _ _ _ K K 0) _)) (tryL' K bc a h cont us hs cs n)
    rw [chkS_eq, ih]

def goS (K base : ℕ) (l : List ℕ) : ℕ → ℕ → ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
    (fun it rest ih us hs cs =>
      tryS K (Nat.lor base (orA' rest)) (fld it 0) (fld it 1) ih us hs cs (Nat.succ K)) l

theorem goS_eq (K base : ℕ) (l : List ℕ) : goS K base l = go' K base l := by
  induction l with
  | nil => rfl
  | cons it rest ih =>
    funext us hs cs
    show tryS K (Nat.lor base (orA' rest)) (fld it 0) (fld it 1) (goS K base rest) us hs cs
      (Nat.succ K) = tryL' K (Nat.lor base (orA' rest)) (fld it 0) (fld it 1) (go' K base rest)
      us hs cs (Nat.succ K)
    rw [tryS_eq, ih]

def classQS (K : ℕ) (as : List ℕ) : Bool :=
  (fun t => (fun t2 => (fun items =>
      goS K (fcov' t t2 as)
        (@Bool.rec (fun _ => List ℕ) items (sortD' items items) (Nat.blt 1 K)) 0 0 0)
    (vs' t t2 as)) (tw' (mapP' t as) 0 0)) (tw' as 0 0)

def classPS (l : List ℕ) (k : ℕ) : Bool := classQS (Nat.sub (Nat.succ k) (len' l)) (mapW' l)

theorem classPS_eq : classPS = classP' := by
  funext l k
  show goS _ _ _ 0 0 0 = go' _ _ _ 0 0 0
  rw [goS_eq]

-- CANONICAL LOOKUP AND REFUTED STATES: a child with K = k + 1 - |l| at least 2 is replaced by
-- the smallest of its 4 images (all images can reach the target together or not at all).  It
-- is closed when that image is in the table of the next level, or in a list `R` of images
-- refuted once by the rule (checked by its own theorems), else the rule must refute it.

/-- the smaller of two sorted lists (lexicographic). -/
noncomputable def minL (a b : List ℕ) : List ℕ := @Ordering.rec (fun _ => List ℕ) a a b (lcmp' a b)

theorem minL_cases (a b : List ℕ) : minL a b = a ∨ minL a b = b := by
  unfold minL
  cases lcmp' a b
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- sorted image of a list. -/
noncomputable def img (f : ℕ → ℕ) (l : List ℕ) : List ℕ := sort' (map' f l)

/-- the smallest of the 4 images. -/
noncomputable def canon (l : List ℕ) : List ℕ := minL (minL (minL l (img sig1 l)) (img sig2 l)) (img sig3 l)

theorem img_reach {m : Bool} {f : ℕ → ℕ} (hf : BitPerm f) (hb : BaseOK f) {l : List ℕ} {k : ℕ}
    (hnd : l.Nodup) (hR : Reach m l.toFinset k) :
    (img f l).Nodup ∧ Reach m (img f l).toFinset k := by
  unfold img
  rw [map'_eq]
  have hp := sort'_perm (l.map f)
  refine ⟨hp.nodup_iff.mpr (List.Nodup.map (fun a b h => hf.inj h) hnd), ?_⟩
  have e : (sort' (l.map f)).toFinset = l.toFinset.image f := by
    rw [List.toFinset_eq_of_perm _ _ hp]
    ext y
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
  rw [e]
  exact hR.image hf hb

theorem canon_reach {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hR : Reach m l.toFinset k) :
    (canon l).Nodup ∧ Reach m (canon l).toFinset k := by
  have h1 := img_reach sig1_perm sig1_base hnd hR
  have h2 := img_reach sig2_perm sig2_base hnd hR
  have h3 := img_reach sig3_perm sig3_base hnd hR
  unfold canon
  rcases minL_cases (minL (minL l (img sig1 l)) (img sig2 l)) (img sig3 l) with e | e <;> rw [e]
  · rcases minL_cases (minL l (img sig1 l)) (img sig2 l) with e | e <;> rw [e]
    · rcases minL_cases l (img sig1 l) with e | e <;> rw [e]
      · exact ⟨hnd, hR⟩
      · exact h1
    · exact h2
  · exact h3

/-- the rule with canonical lookup in `T` and `R` for `K ≥ 2` at level `k0`, else `symP`. -/
noncomputable def RP (P : List ℕ → ℕ → Bool) (T R : Tree) (k0 : ℕ) (l : List ℕ) (k : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) (symP P T k0 l k)
    (forceL (canon l) (fun c => band (bnot (bor (has' T c) (has' R c))) (P c k)))
    (band (Nat.beq k k0) (Nat.ble 2 (Nat.sub (Nat.succ k) (len' l))))

theorem RP_ok {m : Bool} {P : List ℕ → ℕ → Bool} {T R : Tree} {k0 : ℕ}
    (hP : PruneOK m P) (hT : Inv m T k0) (hRi : Inv m R k0) : PruneOK m (RP P T R k0) := by
  intro l k hnd hR
  unfold RP
  cases hb : band (Nat.beq k k0) (Nat.ble 2 (Nat.sub (Nat.succ k) (len' l)))
  · exact symP_ok hP hT l k hnd hR
  · show forceL (canon l) (fun c => band (bnot (bor (has' T c) (has' R c))) (P c k)) = true
    rw [forceL_eq]
    rw [band_eq, Bool.and_eq_true] at hb
    have e : k = k0 := Nat.eq_of_beq_eq_true hb.1
    subst e
    obtain ⟨hnd', hR'⟩ := canon_reach hnd hR
    have hTf : has' T (canon l) = false := by
      cases h : has' T (canon l)
      · rfl
      · rw [has'_eq] at h; exact absurd hR' (hT _ h)
    have hRf : has' R (canon l) = false := by
      cases h : has' R (canon l)
      · rfl
      · rw [has'_eq] at h; exact absurd hR' (hRi _ h)
    rw [hTf, hRf, hP _ k hnd' hR']
    rfl

/-- one level with the canonical lookup. -/
theorem level_R {m : Bool} {P : List ℕ → ℕ → Bool} {prev R T : Tree} {k : ℕ}
    (hP : PruneOK m P) (hinv : Inv m prev k) (hRi : Inv m R k)
    (h : tall (expFast m (RP P prev R k) prev k) T = true) : Inv m T (k + 1) :=
  level_fast (RP_ok hP hinv hRi) hinv h

/-- a list of refuted states: every entry is sorted and refuted by the rule. -/
def refOK (P : List ℕ → ℕ → Bool) (k : ℕ) (x : List ℕ) : Bool := band (sortedB x) (bnot (P x k))

theorem refuted {m : Bool} {P : List ℕ → ℕ → Bool} {R : Tree} {k : ℕ} (hP : PruneOK m P)
    (h : tall (refOK P k) R = true) : Inv m R k := by
  intro x hx hR
  have h1 := thas_all _ R x h hx
  unfold refOK at h1
  rw [band_eq, bnot_eq, Bool.and_eq_true] at h1
  have h2 := hP x k (sortedB_nodup h1.1) hR
  rw [h2] at h1
  exact Bool.noConfusion h1.2

theorem inv_nil (m : Bool) (k : ℕ) : Inv m BinaryTree.nil k := by
  intro x hx
  simp [thas] at hx

/-- the class rule with all its auxiliary definitions unfolded (one closed term for the kernel). -/
noncomputable def cpSub : {f : List ℕ → ℕ → Bool // f = classPS} := by
  refine ⟨?f, ?h⟩
  case h =>
    delta classPS classQS goS tryS chkS chkA' spr repF fld put subM hull hullC rowsOf colsOf orS
      orSL rowM full band bor bnot vs' fcov' priv tw' mapP' mapW' rectW' rect' tb' len' orA' sortD'
      insD' degI'
    beta_reduce
    exact rfl

noncomputable def cpF : List ℕ → ℕ → Bool := cpSub.1

theorem cpF_sound (m : Bool) : PruneOK m cpF := by
  have e : cpF = classP' := cpSub.2.trans classPS_eq
  rw [e]
  exact classP'_sound m

/-- the pruning rule of the table: one-round rectangle test, then the class rule. -/
noncomputable def PR (l : List ℕ) (k : ℕ) : Bool := rectP1' l k && cpF l k

theorem PR_sound : PruneOK false PR := PruneOK.and (rectP1'_ok false) (cpF_sound false)


def T1 : Tree := .nil
noncomputable def T1_q : Bool := tall (expFast false (RP PR BinaryTree.nil BinaryTree.nil 0) BinaryTree.nil 0) T1
#ktime T1_q
def T2 : Tree := .nil
noncomputable def T2_q : Bool := tall (expFast false (RP PR T1 BinaryTree.nil 1) T1 1) T2
#ktime T2_q
def T3 : Tree := .nil
noncomputable def T3_q : Bool := tall (expFast false (RP PR T2 BinaryTree.nil 2) T2 2) T3
#ktime T3_q
def T4 : Tree := .nil
noncomputable def T4_q : Bool := tall (expFast false (RP PR T3 BinaryTree.nil 3) T3 3) T4
#ktime T4_q
def T5 : Tree := .nil
noncomputable def T5_q : Bool := tall (expFast false (RP PR T4 BinaryTree.nil 4) T4 4) T5
#ktime T5_q
def T6 : Tree := (.node [2726,902208,5689661,8827215,11083800,15875395,16010545] .nil .nil)
noncomputable def T6_q : Bool := tall (expFast false (RP PR T5 BinaryTree.nil 5) T5 5) T6
#ktime T6_q
def T7 : Tree := (.node [2726,902208,5689661,8532035,8827215,11083800,15731968,16010545] (.node [67,3328,506668,3275430,5689661,7684279,11083800,13501056] .nil .nil) .nil)
noncomputable def T7_q : Bool := tall (expFast false (RP PR T6 BinaryTree.nil 6) T6 6) T7
#ktime T7_q
def T8 : Tree := (.node [67,506668,1048428,3275430,5689661,7684279,11083800,13501056,15731968] (.node [67,3328,113184,506668,3227782,5689661,7684279,11083800,13501056] .nil .nil) .nil)
noncomputable def T8_q : Bool := tall (expFast false (RP PR T7 BinaryTree.nil 7) T7 7) T8
#ktime T8_q
def T9aa : Tree := (.node [640,113184,902208,3227782,5689661,8827215,11083800,15875395,16010545] (.node [67,113184,506668,1037644,3227782,5689661,7684279,11083800,13501056,15731968] (.node [57,113184,430348,902208,3227782,8532035,8632931,13501056,15731968,15814022] (.node [24,430348,902208,3275430,5521457,8632931,13501056,15814022,15875395] .nil .nil) .nil) (.node [67,506668,902208,3275430,5689661,7684279,11083800,13501056,15731968] (.node [67,113184,506668,1048428,3227782,5689661,7684279,11083800,13501056,15731968] .nil .nil) .nil)) (.node [1728,113184,430348,3227782,3275430,5521457,5689661,8532035,11083800,15731968] (.node [664,113184,430348,902208,3227782,5521457,5689661,8532035,15731968,15875395] (.node [664,113184,430348,902208,3227782,3275430,5521457,8532035,15731968,15875395] .nil .nil) .nil) (.node [113184,430348,902208,3227782,3275430,5521457,8532059,13501056,15731992,15875419] (.node [113184,430348,902208,3227782,3275430,5521457,8532059,13501056,15731992,15875395] .nil .nil) .nil)))
noncomputable def T9aa_q : Bool := tall (expFast false (RP PR T8 BinaryTree.nil 8) T8 8) T9aa
#ktime T9aa_q
def T9ab : Tree := (.node [113184,430348,902208,3227782,5521457,5689661,8532675,11083800,15732608,15875395] (.node [113184,430348,902208,3227782,5521457,5689661,8532163,11083800,15732480,15875395] (.node [113184,430348,902208,3227782,3275454,5521457,8532035,13501080,15731968,15875395] (.node [113184,430348,902208,3227782,3275430,5521465,8532059,13501056,15731968,15875419] .nil .nil) .nil) (.node [113184,430348,902208,3227782,5521457,5689661,8532163,11083800,15732480,15876035] (.node [113184,430348,902208,3227782,5521457,5689661,8532163,11083800,15732480,15875523] .nil .nil) .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,8632955,13501056,15731968,15814046] (.node [113184,430348,902208,3227782,5521457,5690301,8532035,11084440,15731968,15875395] (.node [113184,430348,902208,3227782,5521457,5689661,8532675,11083800,15732608,15876035] .nil .nil) .nil) (.node [113184,430348,902208,3227782,5521457,8532059,8632955,13501056,15731992,15814046] (.node [113184,430348,902208,3227782,5521457,8532035,8632955,13501056,15731992,15814046] .nil .nil) .nil)))
noncomputable def T9ab_q : Bool := tall (expFast false (RP PR T8 BinaryTree.nil 8) T8 8) T9ab
#ktime T9ab_q
def T9a : Tree := .node [113184,430348,902208,3227782,3275430,5521465,8532059,13501056,15731968,15875395] T9aa T9ab
noncomputable def T9a_q : Bool := expFast false (RP PR T8 BinaryTree.nil 8) T8 8 [113184,430348,902208,3227782,3275430,5521465,8532059,13501056,15731968,15875395]
#ktime T9a_q
def T9ba : Tree := (.node [113184,430348,902208,3227806,3275430,5521457,8532059,13501056,15731968,15875419] (.node [113184,430348,902208,3227782,5522097,5689661,8532675,11083800,15731968,15875395] (.node [113184,430348,902208,3227782,5521969,5689661,8532163,11083800,15731968,15875523] (.node [113184,430348,902208,3227782,5521465,8532059,8632955,13501056,15731968,15814022] .nil .nil) .nil) (.node [113184,430348,902208,3227806,3275430,5521457,8532059,13501056,15731968,15875395] (.node [113184,430348,902208,3227782,5522097,5689661,8532675,11083800,15731968,15876035] .nil .nil) .nil)) (.node [113184,430348,902208,3227806,5521457,8532035,8632931,13501080,15731968,15814022] (.node [113184,430348,902208,3227806,3275454,5521457,8532059,13501056,15731968,15875419] (.node [113184,430348,902208,3227806,3275454,5521457,8532035,13501080,15731968,15875395] .nil .nil) .nil) (.node [113184,430348,902208,3227806,5521457,8532059,8632955,13501056,15731968,15814046] (.node [113184,430348,902208,3227806,5521457,8532035,8632931,13501080,15731968,15814046] .nil .nil) .nil)))
noncomputable def T9ba_q : Bool := tall (expFast false (RP PR T8 BinaryTree.nil 8) T8 8) T9ba
#ktime T9ba_q
def T9bb : Tree := (.node [113184,430988,902208,3227782,5522097,5689661,8532035,11083800,15731968,15875395] (.node [113184,430348,902848,3227782,5521457,5689661,8532035,11083800,15732608,15876035] (.node [113184,430348,902848,3227782,5521457,5689661,8532035,11083800,15731968,15876035] (.node [113184,430348,902208,3228294,5521457,5689661,8532675,11083800,15731968,15876035] .nil .nil) .nil) (.node [113184,430476,902208,3227782,5521969,5689661,8532035,11083800,15731968,15875395] (.node [113184,430348,3227782,3275430,5522545,5689661,8533059,11083800,13501056,15731968] .nil .nil) .nil)) (.node [113184,902208,3227782,5689661,8532035,8895343,11083800,13501056,15732001,15814055] (.node [113184,902208,3227782,5689661,8532035,8633191,11083800,13501056,15731968,16076215] (.node [113184,902208,3227782,5689661,8532035,8632931,11084060,13501056,15731968,16076215] .nil .nil) .nil) (.node [113184,902208,3227782,5689661,8827215,11083800,13546447,15875395,16010545,16666545] .nil .nil)))
noncomputable def T9bb_q : Bool := tall (expFast false (RP PR T8 BinaryTree.nil 8) T8 8) T9bb
#ktime T9bb_q
def T9b : Tree := .node [113184,430348,902208,3228294,5521457,5689661,8532675,11083800,15731968,15875395] T9ba T9bb
noncomputable def T9b_q : Bool := expFast false (RP PR T8 BinaryTree.nil 8) T8 8 [113184,430348,902208,3228294,5521457,5689661,8532675,11083800,15731968,15875395]
#ktime T9b_q
def T9 : Tree := .node [113184,430348,902208,3227782,5521465,8532035,8632955,13501056,15731968,15814022] T9a T9b
noncomputable def T9_q : Bool := expFast false (RP PR T8 BinaryTree.nil 8) T8 8 [113184,430348,902208,3227782,5521465,8532035,8632955,13501056,15731968,15814022]
#ktime T9_q
def R9 : Tree := (.node [49,113184,430348,902208,3227782,8532059,13501056,15731992] (.node [24,113184,430348,3227782,5522545,8533059,13501056,15731968] (.node [24,113184,430348,902208,3227782,5522097,8532675,15731968] (.node [24,113184,430348,902208,3227782,5521457,8532675,15732608] (.node [24,113184,430348,902208,3227782,5521457,8532163,15732480] .nil .nil) (.node [24,113184,430348,902208,3227782,5521969,8532163,15731968] .nil .nil)) (.node [24,113184,430348,902848,3227782,5521457,8532035,15732608] (.node [24,113184,430348,902208,3228294,5521457,8532675,15731968] .nil .nil) .nil)) (.node [33,113184,430348,902232,3227782,8532059,13501056,15731968] (.node [24,113184,430988,902208,3227782,5522097,8532035,15731968] (.node [24,113184,430476,902208,3227782,5521969,8532035,15731968] .nil .nil) (.node [33,113184,430348,902208,3227806,8532035,13501080,15731968] .nil .nil)) (.node [49,113184,430348,902208,3227782,8532035,13501056,15731992] (.node [33,113184,430364,902208,3227782,8532035,13501056,15731992] .nil .nil) .nil))) (.node [640,113184,430348,902208,3227806,5521457,8532059,15731968] (.node [57,113184,430348,902208,3227782,8532059,13501056,15731968] (.node [49,113184,430348,902232,3227782,8532059,13501056,15731968] (.node [49,113184,430348,902208,3227806,8532059,13501056,15731968] .nil .nil) (.node [57,113184,430348,902208,3227782,8532035,13501056,15731968] .nil .nil)) (.node [640,113184,430348,902208,3227782,5521465,8532059,15731968] (.node [640,113184,430348,902208,3227782,5521457,8532059,15731992] .nil .nil) .nil)) (.node [640,113208,430348,902208,3227806,5521457,8532035,15731968] (.node [640,113184,430364,902208,3227806,5521457,8532035,15731968] (.node [640,113184,430348,902232,3227782,5521457,8532035,15731992] .nil .nil) .nil) (.node [664,113184,430348,902208,3227806,5521457,8532035,15731968] (.node [664,113184,430348,902208,3227782,5521457,8532035,15731968] .nil .nil) .nil))))
noncomputable def R9_q : Bool := tall (refOK cpF 9) R9
#ktime R9_q
def T10aaaa : Tree := (.node [24,113184,430348,902208,3227782,3275430,5521457,8532035,13501056,15731968,15875419] (.node [24,640,113184,430348,902208,3227782,3275430,5521457,8532035,15731968,15875395] (.node [24,33,113184,430348,902208,3227782,8532035,8632931,13501056,15731968,15814022] .nil .nil) (.node [24,640,113184,430348,902208,3227782,5521457,5689661,8532035,15731968,15875395] .nil .nil)) (.node [24,113184,430348,902208,3227782,3275430,5521457,8532035,13501056,15731992,15875419] (.node [24,113184,430348,902208,3227782,3275430,5521457,8532035,13501056,15731992,15875395] .nil .nil) (.node [24,113184,430348,902208,3227782,3275430,5521457,8532035,13501080,15731968,15875395] .nil .nil)))
noncomputable def T10aaaa_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10aaaa
#ktime T10aaaa_q
def T10aaab : Tree := (.node [24,113184,430348,902208,3227782,5521457,8532035,8632931,13501080,15731968,15814022] (.node [24,113184,430348,902208,3227782,5521457,8532035,8632931,13501056,15731992,15814022] (.node [24,113184,430348,902208,3227782,5521457,8532035,8632931,13501056,15731968,15814046] .nil .nil) (.node [24,113184,430348,902208,3227782,5521457,8532035,8632931,13501056,15731992,15814046] .nil .nil)) (.node [24,113184,430348,902208,3227782,5521465,8532035,8632931,13501056,15731968,15814022] (.node [24,113184,430348,902208,3227782,5521457,8632931,13501056,15814022,15875395] .nil .nil) (.node [24,113184,430348,902208,3275430,5521457,8532035,13501056,15814022,15875395] .nil .nil)))
noncomputable def T10aaab_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10aaab
#ktime T10aaab_q
def T10aaa : Tree := .node [24,113184,430348,902208,3227782,3275430,5521465,8532035,13501056,15731968,15875395] T10aaaa T10aaab
noncomputable def T10aaa_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [24,113184,430348,902208,3227782,3275430,5521465,8532035,13501056,15731968,15875395]
#ktime T10aaa_q
def T10aaba : Tree := (.node [64,114208,430348,3227782,3275430,5521457,5689661,8532035,11083800,13501056,15731968] (.node [57,113184,430348,902208,3227782,8532035,8632931,13501056,15731968] (.node [49,113184,430348,902208,3227782,8532035,8632931,11083800,13501056,15731968,15814022] .nil .nil) (.node [64,113184,431372,3227782,3275430,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil)) (.node [67,113184,430348,506668,902208,3227782,5521457,7684279,11083800,13501056,15731968] (.node [64,114208,430348,3227782,3276454,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil) (.node [67,113184,430348,506668,902208,3227782,5689661,7684279,11083800,13501056,15731968] .nil .nil)))
noncomputable def T10aaba_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10aaba
#ktime T10aaba_q
def T10aabb : Tree := (.node [640,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,15731968,15875395] (.node [67,113184,506668,902208,3227782,5689661,7684279,11083800,13501056,15731968] (.node [67,113184,430348,1037644,3227782,5689661,7684279,11083800,13501056,15731968] .nil .nil) (.node [640,1088,113184,430348,3227782,3275430,5521457,5689661,8532035,11083800,15731968] .nil .nil)) (.node [640,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,15732608,15875395] (.node [640,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,15731968,15876035] .nil .nil) (.node [640,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,15732608,15876035] .nil .nil)))
noncomputable def T10aabb_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10aabb
#ktime T10aabb_q
def T10aab : Tree := .node [67,113184,430348,902208,3275430,5689661,7684279,11083800,13501056,15731968] T10aaba T10aabb
noncomputable def T10aab_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [67,113184,430348,902208,3275430,5689661,7684279,11083800,13501056,15731968]
#ktime T10aab_q
def T10aa : Tree := .node [33,113184,902208,3227782,5689661,8532035,8895343,11083800,13501056,15731968,15814022] T10aaa T10aab
noncomputable def T10aa_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [33,113184,902208,3227782,5689661,8532035,8895343,11083800,13501056,15731968,15814022]
#ktime T10aa_q
def T10abaa : Tree := (.node [640,113184,430348,902208,3227782,5689661,8532035,11083800,15875395,16010545] (.node [640,113184,430348,902208,3227782,5521457,8532035,8827215,11083800,15731968,16010545] (.node [640,113184,430348,902208,3227782,5521457,5690301,8532035,11083800,15731968,15875395] .nil .nil) (.node [640,113184,430348,902208,3227782,5522097,5689661,8532035,11083800,15731968,15875395] .nil .nil)) (.node [640,113184,430348,902848,3227782,5521457,5689661,8532035,11083800,15731968,15875395] (.node [640,113184,430348,902208,3228294,5521457,5689661,8532035,11083800,15731968,15875395] .nil .nil) (.node [640,113184,902208,3227782,5689661,8532035,8827215,11083800,15731968,16010545] .nil .nil)))
noncomputable def T10abaa_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10abaa
#ktime T10abaa_q
def T10ababa : Tree := (.node [113184,113208,430348,902208,3227782,3227806,5521457,8532035,13501056,15731968,15875395] (.node [664,113184,430348,902208,3227782,5521457,5689661,8532035,15731968] .nil .nil) (.node [113184,113208,430348,902208,3227782,5521457,8532035,13501056,15731968,15814046] .nil .nil))
noncomputable def T10ababa_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10ababa
#ktime T10ababa_q
def T10ababb : Tree := (.node [113184,113208,430348,902208,3227782,5521457,8532035,13501056,15731992,15875419] (.node [113184,113208,430348,902208,3227782,5521457,8532035,13501056,15731992,15875395] .nil .nil) (.node [113184,113208,430348,902208,3227782,5521457,8532035,13501080,15731968,15814022] .nil .nil))
noncomputable def T10ababb_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10ababb
#ktime T10ababb_q
def T10abab : Tree := .node [113184,113208,430348,902208,3227782,5521457,8532035,13501056,15731992,15814046] T10ababa T10ababb
noncomputable def T10abab_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,113208,430348,902208,3227782,5521457,8532035,13501056,15731992,15814046]
#ktime T10abab_q
def T10aba : Tree := .node [664,113184,430348,902208,3227782,3275430,5521457,8532035,15731968] T10abaa T10abab
noncomputable def T10aba_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [664,113184,430348,902208,3227782,3275430,5521457,8532035,15731968]
#ktime T10aba_q
def T10abbaa : Tree := (.node [113184,113208,430348,902208,3227782,5521465,8532035,13501056,15731968,15875395] (.node [113184,113208,430348,902208,3227782,5521465,8532035,13501056,15731968,15814022] .nil .nil) (.node [113184,113208,430348,902208,3227806,5521457,8532035,13501056,15731968,15814046] .nil .nil))
noncomputable def T10abbaa_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10abbaa
#ktime T10abbaa_q
def T10abbab : Tree := (.node [113184,114208,430348,3227782,3227846,5521457,5689661,8532035,11083800,13501056,15731968] (.node [113184,113444,902208,3227782,5689661,8532035,11083800,13501056,15731968,16076215] .nil .nil) (.node [113184,114208,430348,3227782,5521521,5689661,8532035,11083800,13501056,15731968] .nil .nil))
noncomputable def T10abbab_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10abbab
#ktime T10abbab_q
def T10abba : Tree := .node [113184,113208,430348,902208,3227806,5521457,8532035,13501056,15731968,15875395] T10abbaa T10abbab
noncomputable def T10abba_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,113208,430348,902208,3227806,5521457,8532035,13501056,15731968,15875395]
#ktime T10abba_q
def T10abbba : Tree := (.node [113184,114272,430348,3227782,5521457,5689661,8532035,11083800,13501056,15732032] (.node [113184,114272,430348,3227782,3228870,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,114272,430348,3227782,5521457,5689661,8532035,11083800,13502144,15731968] .nil .nil))
noncomputable def T10abbba_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10abbba
#ktime T10abbba_q
def T10abbbb : Tree := (.node [113184,430348,506668,902208,3227782,5521457,7684279,8532035,11083800,13501056,15732032] (.node [113184,114272,430348,3228870,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,506668,902208,3227782,5521457,7684343,8532035,11083800,13501056,15731968] .nil .nil))
noncomputable def T10abbbb_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10abbbb
#ktime T10abbbb_q
def T10abbb : Tree := .node [113184,114272,430348,3227782,5522545,5689661,8532035,11083800,13501056,15731968] T10abbba T10abbbb
noncomputable def T10abbb_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,114272,430348,3227782,5522545,5689661,8532035,11083800,13501056,15731968]
#ktime T10abbb_q
def T10abb : Tree := .node [113184,114208,430348,3227846,5521457,5689661,8532035,11083800,13501056,15731968] T10abba T10abbb
noncomputable def T10abb_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,114208,430348,3227846,5521457,5689661,8532035,11083800,13501056,15731968]
#ktime T10abb_q
def T10ab : Tree := .node [113184,113208,430348,902208,3227782,5521457,8532035,13501080,15731968,15875395] T10aba T10abb
noncomputable def T10ab_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,113208,430348,902208,3227782,5521457,8532035,13501080,15731968,15875395]
#ktime T10ab_q
def T10a : Tree := .node [640,113184,430348,902208,3227782,5521457,5689661,8532035,11084440,15731968,15875395] T10aa T10ab
noncomputable def T10a_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [640,113184,430348,902208,3227782,5521457,5689661,8532035,11084440,15731968,15875395]
#ktime T10a_q
def T10baaaa : Tree := (.node [113184,430348,506668,902208,3227846,5521457,7684279,8532035,11083800,13501056,15731968] (.node [113184,430348,506668,902208,3227782,5521521,7684343,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,506668,902208,3227846,5521457,7684343,8532035,11083800,13501056,15731968] .nil .nil))
noncomputable def T10baaaa_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10baaaa
#ktime T10baaaa_q
def T10baaaba : Tree := (.node [113184,430348,902208,3227782,3275430,5521465,8532059,13501056,15731968] .nil .nil)
noncomputable def T10baaaba_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10baaaba
#ktime T10baaaba_q
def T10baaabb : Tree := (.node [113184,430348,902208,3227782,5521457,5689661,8532163,11083800,15732480] .nil .nil)
noncomputable def T10baaabb_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10baaabb
#ktime T10baaabb_q
def T10baaab : Tree := .node [113184,430348,902208,3227782,3275454,5521457,8532035,13501080,15731968] T10baaaba T10baaabb
noncomputable def T10baaab_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,430348,902208,3227782,3275454,5521457,8532035,13501080,15731968]
#ktime T10baaab_q
def T10baaa : Tree := .node [113184,430348,902208,3227782,3275430,5521457,8532059,13501056,15731992] T10baaaa T10baaab
noncomputable def T10baaa_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,430348,902208,3227782,3275430,5521457,8532059,13501056,15731992]
#ktime T10baaa_q
def T10baab : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731976,15814022] (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968,15814030] (.node [113184,430348,902208,3227782,5521457,5690301,8532035,11084440,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968,15814046] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731992,15814022] (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731976,15814030] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731992,15814046] .nil .nil)))
noncomputable def T10baab_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10baab
#ktime T10baab_q
def T10baa : Tree := .node [113184,430348,902208,3227782,5521457,5689661,8532675,11083800,15732608] T10baaa T10baab
noncomputable def T10baa_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,430348,902208,3227782,5521457,5689661,8532675,11083800,15732608]
#ktime T10baa_q
def T10babaaa : Tree := (.node [113184,430348,902208,3227782,5521457,8532059,8632955,13501056,15731992] .nil .nil)
noncomputable def T10babaaa_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10babaaa
#ktime T10babaaa_q
def T10babaab : Tree := (.node [113184,430348,902208,3227782,5521457,8532059,13501056,15731992,15875419] .nil .nil)
noncomputable def T10babaab_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10babaab
#ktime T10babaab_q
def T10babaa : Tree := .node [113184,430348,902208,3227782,5521457,8532059,13501056,15731992,15875395] T10babaaa T10babaab
noncomputable def T10babaa_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,430348,902208,3227782,5521457,8532059,13501056,15731992,15875395]
#ktime T10babaa_q
def T10bababa : Tree := (.node [113184,430348,902208,3227782,5521465,8532035,8632955,13501056,15731968] .nil .nil)
noncomputable def T10bababa_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10bababa
#ktime T10bababa_q
def T10bababb : Tree := (.node [113184,430348,902208,3227782,5521465,8532059,13501056,15731968,15814022] .nil .nil)
noncomputable def T10bababb_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10bababb
#ktime T10bababb_q
def T10babab : Tree := .node [113184,430348,902208,3227782,5521465,8532059,8632955,13501056,15731968] T10bababa T10bababb
noncomputable def T10babab_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,430348,902208,3227782,5521465,8532059,8632955,13501056,15731968]
#ktime T10babab_q
def T10baba : Tree := .node [113184,430348,902208,3227782,5521465,8532035,8632931,11083800,13501056,15731968,15814022] T10babaa T10babab
noncomputable def T10baba_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,430348,902208,3227782,5521465,8532035,8632931,11083800,13501056,15731968,15814022]
#ktime T10baba_q
def T10babbaa : Tree := (.node [113184,430348,902208,3227782,5521465,8532059,13501056,15731968,15875419] .nil .nil)
noncomputable def T10babbaa_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10babbaa
#ktime T10babbaa_q
def T10babbab : Tree := (.node [113184,430348,902208,3227782,5522097,5689661,8532675,11083800,15731968] .nil .nil)
noncomputable def T10babbab_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10babbab
#ktime T10babbab_q
def T10babba : Tree := .node [113184,430348,902208,3227782,5521969,5689661,8532163,11083800,15731968] T10babbaa T10babbab
noncomputable def T10babba_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,430348,902208,3227782,5521969,5689661,8532163,11083800,15731968]
#ktime T10babba_q
def T10babbb : Tree := (.node [113184,430348,902208,3227782,5689661,8532035,8632931,11083800,13501056,15732001,15814055] (.node [113184,430348,902208,3227782,5689661,8532035,8632931,11083800,13501056,15731968,15814055] .nil .nil) (.node [113184,430348,902208,3227782,5689661,8532035,8632931,11083833,13501056,15731968,15814022] .nil .nil))
noncomputable def T10babbb_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10babbb
#ktime T10babbb_q
def T10babb : Tree := .node [113184,430348,902208,3227782,5689661,8456227,8532035,11083800,13501056,15731968,15814022] T10babba T10babbb
noncomputable def T10babb_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,430348,902208,3227782,5689661,8456227,8532035,11083800,13501056,15731968,15814022]
#ktime T10babb_q
def T10bab : Tree := .node [113184,430348,902208,3227782,5521465,8532059,13501056,15731968,15875395] T10baba T10babb
noncomputable def T10bab_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,430348,902208,3227782,5521465,8532059,13501056,15731968,15875395]
#ktime T10bab_q
def T10ba : Tree := .node [113184,430348,902208,3227782,5521457,8532035,8632955,13501056,15731992] T10baa T10bab
noncomputable def T10ba_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,430348,902208,3227782,5521457,8532035,8632955,13501056,15731992]
#ktime T10ba_q
def T10bbaaa : Tree := (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13538188,15731968,16011057] (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15875907,16011057] .nil .nil) (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13538188,15732480,16011057] .nil .nil))
noncomputable def T10bbaaa_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10bbaaa
#ktime T10bbaaa_q
def T10bbaaba : Tree := (.node [113184,430348,902208,3227806,3275454,5521457,8532035,13501080,15731968] .nil .nil)
noncomputable def T10bbaaba_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10bbaaba
#ktime T10bbaaba_q
def T10bbaabb : Tree := (.node [113184,430348,902208,3227806,5521457,8532035,8632931,13501080,15731968] .nil .nil)
noncomputable def T10bbaabb_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10bbaabb
#ktime T10bbaabb_q
def T10bbaab : Tree := .node [113184,430348,902208,3227806,3275454,5521457,8532059,13501056,15731968] T10bbaaba T10bbaabb
noncomputable def T10bbaab_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,430348,902208,3227806,3275454,5521457,8532059,13501056,15731968]
#ktime T10bbaab_q
def T10bbaa : Tree := .node [113184,430348,902208,3227806,3275430,5521457,8532059,13501056,15731968] T10bbaaa T10bbaab
noncomputable def T10bbaa_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,430348,902208,3227806,3275430,5521457,8532059,13501056,15731968]
#ktime T10bbaa_q
def T10bbabaa : Tree := (.node [113184,430348,902208,3227806,5521457,8532035,13501080,15731968,15814046] .nil .nil)
noncomputable def T10bbabaa_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10bbabaa
#ktime T10bbabaa_q
def T10bbabab : Tree := (.node [113184,430348,902208,3227806,5521457,8532059,8632955,13501056,15731968] .nil .nil)
noncomputable def T10bbabab_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10bbabab
#ktime T10bbabab_q
def T10bbaba : Tree := .node [113184,430348,902208,3227806,5521457,8532035,13501080,15731968,15875395] T10bbabaa T10bbabab
noncomputable def T10bbaba_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,430348,902208,3227806,5521457,8532035,13501080,15731968,15875395]
#ktime T10bbaba_q
def T10bbabb : Tree := (.node [113184,430348,902208,3228294,5689661,8532035,11083800,13538188,15731968,16010545] (.node [113184,430348,902208,3228294,5689661,8532035,11083800,13501056,15875395,16010545] .nil .nil) (.node [113184,430348,902208,3275430,5689661,8532035,11083800,13501056,15875395,16076215] .nil .nil))
noncomputable def T10bbabb_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10bbabb
#ktime T10bbabb_q
def T10bbab : Tree := .node [113184,430348,902208,3228294,5521457,5689661,8532675,11083800,15731968] T10bbaba T10bbabb
noncomputable def T10bbab_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,430348,902208,3228294,5521457,5689661,8532675,11083800,15731968]
#ktime T10bbab_q
def T10bba : Tree := .node [113184,430348,902208,3227806,5521457,8532035,13501080,15731968,15814022] T10bbaa T10bbab
noncomputable def T10bba_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,430348,902208,3227806,5521457,8532035,13501080,15731968,15814022]
#ktime T10bba_q
def T10bbbaaa : Tree := (.node [113184,430348,3227782,5522545,5689661,8533059,11083800,13501056,15731968] .nil .nil)
noncomputable def T10bbbaaa_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10bbbaaa
#ktime T10bbbaaa_q
def T10bbbaab : Tree := (.node [113184,430988,902208,3227782,5522097,5689661,8532035,11083800,15731968] .nil .nil)
noncomputable def T10bbbaab_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10bbbaab
#ktime T10bbbaab_q
def T10bbbaa : Tree := .node [113184,430476,902208,3227782,5521969,5689661,8532035,11083800,15731968] T10bbbaaa T10bbbaab
noncomputable def T10bbbaa_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,430476,902208,3227782,5521969,5689661,8532035,11083800,15731968]
#ktime T10bbbaa_q
def T10bbbab : Tree := (.node [113184,506668,1048428,3227782,5689661,7684279,8242423,8532035,11083800,13501056,15731968] (.node [113184,506668,1037644,3227782,5689661,7684279,8242423,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,902208,3227782,3275430,5689661,8827215,11083800,13501056,15875395,16010545] .nil .nil))
noncomputable def T10bbbab_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10bbbab
#ktime T10bbbab_q
def T10bbba : Tree := .node [113184,506668,1037644,3227782,5689661,6145137,7684279,8532035,11083800,13501056,15731968] T10bbbaa T10bbbab
noncomputable def T10bbba_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,506668,1037644,3227782,5689661,6145137,7684279,8532035,11083800,13501056,15731968]
#ktime T10bbba_q
def T10bbbb : Tree := (.node [113184,902208,3275430,5521457,5689661,8827215,11083800,13501056,15814022,15875395] (.node [113184,902208,3227782,5689661,8651009,8827215,11083800,13501056,15875395,16010545] (.node [113184,902208,3227782,5689661,8532035,8895343,11083833,13501056,15731968] .nil .nil) (.node [113184,902208,3227782,5689661,8827215,11083800,13501056,13546447,15875395,16010545] .nil .nil)) (.node [430348,902208,3275430,5521457,5689661,8632931,11083800,13501056,15814022,15875395] (.node [113184,902208,3275430,5689661,7684279,8827215,11083800,13501056,15731968,15875395] .nil .nil) .nil))
noncomputable def T10bbbb_q : Bool := tall (expFast false (RP PR T9 R9 9) T9 9) T10bbbb
#ktime T10bbbb_q
def T10bbb : Tree := .node [113184,902208,3227782,5689661,8532035,8895343,11083800,13501056,15732001] T10bbba T10bbbb
noncomputable def T10bbb_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,902208,3227782,5689661,8532035,8895343,11083800,13501056,15732001]
#ktime T10bbb_q
def T10bb : Tree := .node [113184,430348,902848,3227782,5521457,5689661,8532035,11083800,15732608] T10bba T10bbb
noncomputable def T10bb_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,430348,902848,3227782,5521457,5689661,8532035,11083800,15732608]
#ktime T10bb_q
def T10b : Tree := .node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15875395,16011057] T10ba T10bb
noncomputable def T10b_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15875395,16011057]
#ktime T10b_q
def T10 : Tree := .node [113184,430348,506668,902208,3227782,5521521,7684279,8532035,11083800,13501056,15731968] T10a T10b
noncomputable def T10_q : Bool := expFast false (RP PR T9 R9 9) T9 9 [113184,430348,506668,902208,3227782,5521521,7684279,8532035,11083800,13501056,15731968]
#ktime T10_q
def R10aaa : Tree := (.node [2,113184,430348,902232,3227782,5521457,8532035,13501056,15731992] (.node [1,113208,430348,902208,3227782,5521457,8532035,13501056,15731992] (.node [1,113184,430348,902232,3227782,5521457,8532035,13501056,15731992] (.node [1,113184,430348,902208,3227806,5521457,8532035,13501080,15731968] (.node [1,113184,430348,902208,3227782,5521465,8532059,13501056,15731968] (.node [1,113184,430348,902208,3227782,5521457,8532059,13501056,15731992] .nil .nil) .nil) (.node [1,113184,430348,902208,3227806,5521457,8532059,13501056,15731968] .nil .nil)) (.node [1,113184,430364,902208,3227782,5521457,8532035,13501056,15731992] (.node [1,113184,430348,902232,3227782,5521457,8532059,13501056,15731968] .nil .nil) (.node [1,113184,430364,902208,3227806,5521457,8532035,13501056,15731968] .nil .nil))) (.node [2,113184,430348,902208,3227782,5521457,8532059,13501056,15731992] (.node [1,113208,430348,902208,3227782,5521465,8532035,13501056,15731968] (.node [1,113208,430348,902208,3227782,5521457,8532035,13501080,15731968] .nil .nil) (.node [1,113208,430348,902208,3227806,5521457,8532035,13501056,15731968] .nil .nil)) (.node [2,113184,430348,902208,3227806,5521457,8532035,13501080,15731968] (.node [2,113184,430348,902208,3227782,5521465,8532059,13501056,15731968] .nil .nil) (.node [2,113184,430348,902208,3227806,5521457,8532059,13501056,15731968] .nil .nil)))) (.node [12,113208,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [3,113184,430348,902208,3227782,5521457,11083800,13501056,15732032] (.node [2,113208,430348,902208,3227782,5521457,8532035,13501056,15731992] (.node [2,113184,430364,902208,3227782,5521457,8532035,13501056,15731992] .nil .nil) (.node [3,1088,113184,430348,3227782,5521457,11083800,13501056,15731968] .nil .nil)) (.node [12,113184,430348,902208,3227806,5521457,8532035,13501080,15731968] (.node [12,113184,430348,902208,3227782,5521457,8532059,13501056,15731968] .nil .nil) (.node [12,113184,430348,902208,3227806,5521457,8532059,13501056,15731968] .nil .nil))) (.node [24,33,113184,430348,902208,3227782,8532035,13501080,15731968] (.node [24,33,113184,430348,902208,3227782,8532035,13501056,15731968] (.node [12,113208,430348,902208,3227806,5521457,8532035,13501056,15731968] .nil .nil) (.node [24,33,113184,430348,902208,3227782,8532035,13501056,15731992] .nil .nil)) (.node [24,33,113184,430364,902208,3227782,8532035,13501056,15731968] (.node [24,33,113184,430348,902208,3227782,8532059,13501056,15731968] .nil .nil) (.node [24,49,113184,430348,902208,3227782,8532035,13501056,15731968] .nil .nil)))))
noncomputable def R10aaa_q : Bool := tall (refOK cpF 10) R10aaa
#ktime R10aaa_q
def R10aab : Tree := (.node [24,113184,430348,902208,3228294,5521457,8532035,13538188,15731968] (.node [24,640,113184,430348,902208,3227806,5521457,8532035,15731968] (.node [24,640,113184,430348,902208,3227782,5521457,8532035,15731992] (.node [24,64,114208,430348,3227782,5521457,8532035,13501056,15731968] (.node [24,64,113184,431372,3227782,5521457,8532035,13501056,15731968] .nil .nil) (.node [24,640,113184,430348,902208,3227782,5521457,8532035,15731968] .nil .nil)) (.node [24,640,113184,430348,902208,3227782,5521465,8532035,15731968] (.node [24,640,113184,430348,902208,3227782,5521457,8532035,15732608] .nil .nil) (.node [24,640,113184,430348,902208,3227782,5522097,8532035,15731968] .nil .nil))) (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731970] (.node [24,640,113184,430348,902232,3227782,5521457,8532035,15731968] (.node [24,640,113184,430348,902208,3228294,5521457,8532035,15731968] .nil .nil) (.node [24,640,113184,430348,902848,3227782,5521457,8532035,15731968] .nil .nil)) (.node [24,113184,430348,902208,3227782,5521969,8532035,13538188,15731968] (.node [24,113184,430348,902208,3227782,5521457,8532035,13538188,15732480] .nil .nil) (.node [24,113184,430348,902208,3227782,6045745,8532035,13501056,15731968] .nil .nil)))) (.node [49,113184,430348,902208,3227782,8532035,11083800,13501056,15731968] (.node [26,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [25,113184,430348,902208,3227782,5521465,8532035,13501056,15731968] (.node [24,113184,902208,3227782,5689661,8827215,13501056,15875395,16010545] .nil .nil) (.node [25,113184,430348,902208,3227782,5521465,8532059,13501056,15731968] .nil .nil)) (.node [26,113184,430348,902208,3227806,5521457,8532059,13501056,15731968] (.node [26,113184,430348,902208,3227782,5521457,8532059,13501056,15731968] .nil .nil) (.node [33,113184,430364,902208,3227782,8532035,11083800,13501056,15731968] .nil .nil))) (.node [64,113184,430348,902208,3227782,5521465,8532059,13501056,15731968] (.node [49,113184,430348,902208,3227782,8532059,11083800,13501056,15731968] (.node [49,113184,430348,902208,3227782,8532051,11083800,13501056,15731968] .nil .nil) (.node [64,113184,430348,902208,3227782,5521457,8532059,13501056,15731992] .nil .nil)) (.node [64,113184,430348,902208,3227806,5521457,8532059,13501056,15731968] (.node [64,113184,430348,902208,3227806,5521457,8532035,13501080,15731968] .nil .nil) (.node [64,113184,430348,902232,3227782,5521457,8532035,13501056,15731992] .nil .nil)))))
noncomputable def R10aab_q : Bool := tall (refOK cpF 10) R10aab
#ktime R10aab_q
def R10aa : Tree := .node [24,49,113184,430348,902208,3227782,8532059,13501056,15731968] R10aaa R10aab
noncomputable def R10aa_q : Bool := refOK cpF 10 [24,49,113184,430348,902208,3227782,8532059,13501056,15731968]
#ktime R10aa_q
def R10aba : Tree := (.node [12288,113184,430348,902208,3227782,5521457,8532059,13501056,15731992] (.node [67,113184,430348,902208,3227782,5521461,11083800,13501056,15731968] (.node [64,113208,430348,902208,3227782,5521457,8532035,13501080,15731968] (.node [64,113184,430364,902208,3227806,5521457,8532035,13501056,15731968] (.node [64,113184,430364,902208,3227782,5521457,8532035,13501056,15731992] .nil .nil) (.node [64,113208,430348,902208,3227782,5521457,8532035,13501056,15731992] .nil .nil)) (.node [64,113208,430348,902208,3227806,5521457,8532035,13501056,15731968] (.node [64,113208,430348,902208,3227782,5521465,8532035,13501056,15731968] .nil .nil) (.node [67,113184,430348,902208,3227782,5521457,11083800,13501056,15731968] .nil .nil))) (.node [88,113184,430348,902232,3227782,5521457,8532059,13501056,15731968] (.node [67,113184,430348,902208,3227846,5521457,11083800,13501056,15731968] (.node [67,113184,430348,902208,3227782,5521521,11083800,13501056,15731968] .nil .nil) (.node [88,113184,430348,902232,3227782,5521457,8532035,13501056,15731968] .nil .nil)) (.node [640,113184,430348,902208,3227782,5521713,8532035,11083800,15731968] (.node [640,1088,113184,430348,3227782,5521457,8532035,11083800,15731968] .nil .nil) (.node [640,506668,902208,3275430,5689661,7684279,8532035,11083800,15731968] .nil .nil)))) (.node [36864,113184,430348,902208,3227806,5521457,8532035,13501080,15731968] (.node [12288,113184,430348,902232,3227782,5521457,8532059,13501056,15731968] (.node [12288,113184,430348,902208,3227806,5521457,8532035,13501080,15731968] (.node [12288,113184,430348,902208,3227782,5521465,8532059,13501056,15731968] .nil .nil) (.node [12288,113184,430348,902208,3227806,5521457,8532059,13501056,15731968] .nil .nil)) (.node [36864,113184,430348,902208,3227782,5521457,8532059,13501056,15731992] (.node [12288,113184,430364,902208,3227782,5521457,8532035,13501056,15731992] .nil .nil) (.node [36864,113184,430348,902208,3227782,5521465,8532059,13501056,15731968] .nil .nil))) (.node [36864,113184,430364,902208,3227782,5521457,8532035,13501056,15731992] (.node [36864,113184,430348,902232,3227782,5521457,8532035,13501056,15731992] (.node [36864,113184,430348,902208,3227806,5521457,8532059,13501056,15731968] .nil .nil) (.node [36864,113184,430348,902232,3227782,5521457,8532059,13501056,15731968] .nil .nil)) (.node [36864,113208,430348,902208,3227782,5521457,8532035,13501056,15731992] (.node [36864,113184,430364,902208,3227806,5521457,8532035,13501056,15731968] .nil .nil) (.node [36864,113208,430348,902208,3227782,5521457,8532035,13501080,15731968] .nil .nil)))))
noncomputable def R10aba_q : Bool := tall (refOK cpF 10) R10aba
#ktime R10aba_q
def R10abb : Tree := (.node [81920,113184,430348,902208,3227782,5521457,8532059,13501056,15731992] (.node [65536,113184,430348,902208,3227806,5521457,8532035,13501080,15731968] (.node [36872,113208,430348,902208,3227782,5521465,8532035,13501056,15731968] (.node [36872,113208,430348,902208,3227782,5521457,8532035,13501056,15731992] (.node [36864,113208,430348,902208,3227806,5521457,8532035,13501056,15731968] .nil .nil) (.node [36872,113208,430348,902208,3227782,5521457,8532035,13501080,15731968] .nil .nil)) (.node [65536,113184,430348,902208,3227782,5521457,8532059,13501056,15731992] (.node [36872,113208,430348,902208,3227806,5521457,8532035,13501056,15731968] .nil .nil) (.node [65536,113184,430348,902208,3227782,5521465,8532059,13501056,15731968] .nil .nil))) (.node [65536,113208,430348,902208,3227806,5521457,8532035,13501056,15731968] (.node [65536,113184,430348,902232,3227782,5521457,8532035,13501056,15731992] (.node [65536,113184,430348,902208,3227806,5521457,8532059,13501056,15731968] .nil .nil) (.node [65536,113184,430364,902208,3227806,5521457,8532035,13501056,15731968] .nil .nil)) (.node [65560,113184,430348,902208,3227806,5521457,8532035,13501056,15731968] (.node [65560,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil) (.node [65560,113208,430348,902208,3227806,5521457,8532035,13501056,15731968] .nil .nil)))) (.node [81920,113208,430348,902208,3227782,5521457,8532035,13501056,15731992] (.node [81920,113184,430348,902232,3227782,5521457,8532035,13501056,15731992] (.node [81920,113184,430348,902208,3227806,5521457,8532035,13501080,15731968] (.node [81920,113184,430348,902208,3227782,5521465,8532059,13501056,15731968] .nil .nil) (.node [81920,113184,430348,902208,3227806,5521457,8532059,13501056,15731968] .nil .nil)) (.node [81920,113184,430364,902208,3227782,5521457,8532035,13501056,15731992] (.node [81920,113184,430348,902232,3227782,5521457,8532059,13501056,15731968] .nil .nil) (.node [81920,113184,430364,902208,3227806,5521457,8532035,13501056,15731968] .nil .nil))) (.node [113184,262144,430348,902208,3227782,5521457,8532059,13501056,15731992] (.node [81920,113208,430348,902208,3227782,5521465,8532035,13501056,15731968] (.node [81920,113208,430348,902208,3227782,5521457,8532035,13501080,15731968] .nil .nil) (.node [81920,113208,430348,902208,3227806,5521457,8532035,13501056,15731968] .nil .nil)) (.node [113184,262144,430348,902208,3227806,5521457,8532059,13501056,15731968] (.node [113184,262144,430348,902208,3227806,5521457,8532035,13501080,15731968] .nil .nil) (.node [113184,262152,430348,902208,3227782,5521465,8532059,13501056,15731968] .nil .nil)))))
noncomputable def R10abb_q : Bool := tall (refOK cpF 10) R10abb
#ktime R10abb_q
def R10ab : Tree := .node [36864,113208,430348,902208,3227782,5521465,8532035,13501056,15731968] R10aba R10abb
noncomputable def R10ab_q : Bool := refOK cpF 10 [36864,113208,430348,902208,3227782,5521465,8532035,13501056,15731968]
#ktime R10ab_q
def R10a : Tree := .node [64,113184,430348,902232,3227782,5521457,8532059,13501056,15731968] R10aa R10ab
noncomputable def R10a_q : Bool := refOK cpF 10 [64,113184,430348,902232,3227782,5521457,8532059,13501056,15731968]
#ktime R10a_q
def R10baa : Tree := (.node [113184,430348,506668,902232,3227782,5521457,8532035,13501056,15731992] (.node [113184,294912,430348,902208,3227806,5521457,8532035,13501080,15731968] (.node [113184,278528,430364,902208,3227782,5521457,8532035,13501056,15731992] (.node [113184,278528,430348,902208,3227806,5521457,8532035,13501080,15731968] (.node [113184,278528,430348,902208,3227782,5521465,8532059,13501056,15731968] .nil .nil) (.node [113184,278528,430348,902208,3227806,5521457,8532059,13501056,15731968] .nil .nil)) (.node [113184,278544,430348,902232,3227782,5521457,8532035,13501056,15731992] (.node [113184,278528,430364,902208,3227806,5521457,8532035,13501056,15731968] .nil .nil) (.node [113184,278544,430348,902232,3227782,5521457,8532059,13501056,15731968] .nil .nil))) (.node [113184,430348,506668,902208,3227782,5521457,8532059,13501056,15731992] (.node [113184,294912,430364,902208,3227806,5521457,8532035,13501056,15731968] (.node [113184,294912,430348,902208,3227806,5521457,8532059,13501056,15731968] .nil .nil) (.node [113184,393216,430348,902208,3227782,5521457,8532059,13501056,15731992] .nil .nil)) (.node [113184,430348,506668,902208,3227806,5521457,8532035,13501080,15731968] (.node [113184,430348,506668,902208,3227782,5521465,8532059,13501056,15731968] .nil .nil) (.node [113184,430348,506668,902208,3227806,5521457,8532059,13501056,15731968] .nil .nil)))) (.node [113184,430348,902208,917088,3227782,5521457,8532059,13501056,15731992] (.node [113184,430348,786432,902208,3227782,5521457,8532059,13501056,15731992] (.node [113184,430348,506684,902208,3227782,5521457,8532035,13501056,15731992] (.node [113184,430348,506668,902232,3227782,5521457,8532059,13501056,15731968] .nil .nil) (.node [113184,430348,506684,902208,3227806,5521457,8532035,13501056,15731968] .nil .nil)) (.node [113184,430348,786432,902208,3227806,5521457,8532035,13501080,15731968] (.node [113184,430348,786432,902208,3227782,5521465,8532059,13501056,15731968] .nil .nil) (.node [113184,430348,786432,902208,3227806,5521457,8532059,13501056,15731968] .nil .nil))) (.node [113184,430348,902208,917112,3227782,5521457,8532035,13501056,15731992] (.node [113184,430348,902208,917088,3227806,5521457,8532035,13501080,15731968] (.node [113184,430348,902208,917088,3227782,5521465,8532059,13501056,15731968] .nil .nil) (.node [113184,430348,902208,917088,3227806,5521457,8532059,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,1037644,3227782,5521465,8532059,13501056,15731968] (.node [113184,430348,902208,1037644,3227782,5521457,8532059,13501056,15731992] .nil .nil) (.node [113184,430348,902208,1037644,3227806,5521457,8532035,13501080,15731968] .nil .nil)))))
noncomputable def R10baa_q : Bool := tall (refOK cpF 10) R10baa
#ktime R10baa_q
def R10bab : Tree := (.node [113184,430348,902208,3227782,5521457,8532059,11759839,13501056,15731992] (.node [113184,430348,902208,3227782,5521457,8532035,11254395,13501056,15731976] (.node [113184,430348,902208,3227782,5521457,8462360,8532035,13501056,15731968] (.node [113184,430348,902208,3227782,3658126,5521465,8532059,13501056,15731968] (.node [113184,430348,902208,3227782,3658126,5521457,8532059,13501056,15731992] .nil .nil) (.node [113184,430348,902208,3227782,4048070,5521465,8532059,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,9434203,13501056,15731992] (.node [113184,430348,902208,3227782,5521457,8462360,8532059,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13546447,15732480] .nil .nil))) (.node [113184,430348,902208,3227782,5521457,8532059,8827231,13501056,15731992] (.node [113184,430348,902208,3227782,5521457,8532059,8632931,13501056,15731992] (.node [113184,430348,902208,3227782,5521457,8532035,11254395,13501056,15731992] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532059,8827215,13501056,15731992] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532059,9434203,13501056,15731992] (.node [113184,430348,902208,3227782,5521457,8532059,9434179,13501056,15731992] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532059,11759815,13501056,15731992] .nil .nil)))) (.node [113184,430348,902208,3227782,5521461,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8532059,13501056,13613728,15731992] (.node [113184,430348,902208,3227782,5521457,8532059,13501056,13513435,15731992] (.node [113184,430348,902208,3227782,5521457,8532059,13501056,13513411,15731992] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532059,13501056,13538188,15731992] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532059,13501056,14053491,15731992] (.node [113184,430348,902208,3227782,5521457,8532059,13501056,13616832,15731992] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532059,13501056,14053499,15731992] .nil .nil))) (.node [113184,430348,902208,3227782,5521465,7684287,8532059,13501056,15731968] (.node [113184,430348,902208,3227782,5521465,5634617,8532059,13501056,15731968] (.node [113184,430348,902208,3227782,5521461,8532035,11083800,13501056,15732032] .nil .nil) (.node [113184,430348,902208,3227782,5521465,6145145,8532059,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,5521465,8532059,8632931,13501056,15731968] (.node [113184,430348,902208,3227782,5521465,8532035,11254395,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521465,8532059,8827215,13501056,15731968] .nil .nil)))))
noncomputable def R10bab_q : Bool := tall (refOK cpF 10) R10bab
#ktime R10bab_q
def R10ba : Tree := .node [113184,430348,902208,1037644,3227806,5521457,8532059,13501056,15731968] R10baa R10bab
noncomputable def R10ba_q : Bool := refOK cpF 10 [113184,430348,902208,1037644,3227806,5521457,8532059,13501056,15731968]
#ktime R10ba_q
def R10bba : Tree := (.node [113184,430348,902208,3227782,5521465,8532059,13501056,15731968,16650112] (.node [113184,430348,902208,3227782,5521465,8532059,13501056,13613728,15731968] (.node [113184,430348,902208,3227782,5521465,8532059,11759839,13501056,15731968] (.node [113184,430348,902208,3227782,5521465,8532059,9434203,13501056,15731968] (.node [113184,430348,902208,3227782,5521465,8532059,9434179,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521465,8532059,11759815,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,5521465,8532059,13501056,13513435,15731968] (.node [113184,430348,902208,3227782,5521465,8532059,13501056,13513411,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521465,8532059,13501056,13538188,15731968] .nil .nil))) (.node [113184,430348,902208,3227782,5521465,8532059,13501056,15731968,15843104] (.node [113184,430348,902208,3227782,5521465,8532059,13501056,14053499,15731968] (.node [113184,430348,902208,3227782,5521465,8532059,13501056,13616832,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521465,8532059,13501056,14566073,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,5521465,8532059,13501056,15731968,16162060] (.node [113184,430348,902208,3227782,5521465,8532059,13501056,15731968,16010553] .nil .nil) (.node [113184,430348,902208,3227782,5521465,8532059,13501056,15731968,16633152] .nil .nil)))) (.node [113184,430348,902208,3227806,3658142,5521457,8532035,13501080,15731968] (.node [113184,430348,902208,3227782,5522097,5689661,8532035,11084440,15731968] (.node [113184,430348,902208,3227782,5521713,8532035,11083800,13501056,15732480] (.node [113184,430348,902208,3227782,5521465,8532059,13501056,15731968,16728710] .nil .nil) (.node [113184,430348,902208,3227782,5521969,8532035,11083800,13546447,15731968] .nil .nil)) (.node [113184,430348,902208,3227806,3658126,5521457,8532035,13501080,15731968] (.node [113184,430348,902208,3227806,3275430,5521457,8532035,13501080,15731968] .nil .nil) (.node [113184,430348,902208,3227806,3658126,5521457,8532059,13501056,15731968] .nil .nil))) (.node [113184,430348,902208,3227806,4048094,5521457,8532035,13501080,15731968] (.node [113184,430348,902208,3227806,4048070,5521457,8532035,13501080,15731968] (.node [113184,430348,902208,3227806,3658142,5521457,8532059,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227806,4048070,5521457,8532059,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227806,5521457,5634609,8532035,13501080,15731968] (.node [113184,430348,902208,3227806,4048094,5521457,8532059,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227806,5521457,5634609,8532059,13501056,15731968] .nil .nil)))))
noncomputable def R10bba_q : Bool := tall (refOK cpF 10) R10bba
#ktime R10bba_q
def R10bbb : Tree := (.node [113184,430348,902208,3227806,5521457,8532035,13501080,15731968,16162060] (.node [113184,430348,902208,3227806,5521457,8532035,11759839,13501080,15731968] (.node [113184,430348,902208,3227806,5521457,7684287,8532035,13501080,15731968] (.node [113184,430348,902208,3227806,5521457,7684279,8532035,13501080,15731968] (.node [113184,430348,902208,3227806,5521457,6145137,8532059,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227806,5521457,7684279,8532059,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227806,5521457,8532035,9434179,13501080,15731968] (.node [113184,430348,902208,3227806,5521457,7684287,8532059,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227806,5521457,8532035,11759815,13501080,15731968] .nil .nil))) (.node [113184,430348,902208,3227806,5521457,8532035,13501080,13616856,15731968] (.node [113184,430348,902208,3227806,5521457,8532035,13501080,13538204,15731968] (.node [113184,430348,902208,3227806,5521457,8532035,13501080,13513435,15731968] .nil .nil) (.node [113184,430348,902208,3227806,5521457,8532035,13501080,13613752,15731968] .nil .nil)) (.node [113184,430348,902208,3227806,5521457,8532035,13501080,14566073,15731968] (.node [113184,430348,902208,3227806,5521457,8532035,13501080,14053491,15731968] .nil .nil) (.node [113184,430348,902208,3227806,5521457,8532035,13501080,15731968,15843104] .nil .nil)))) (.node [113184,430348,902208,3227806,5521457,8532059,11759839,13501056,15731968] (.node [113184,430348,902208,3227806,5521457,8532059,8632931,13501056,15731968] (.node [113184,430348,902208,3227806,5521457,8532035,13501080,15731968,16650136] (.node [113184,430348,902208,3227806,5521457,8532035,13501080,15731968,16633152] .nil .nil) (.node [113184,430348,902208,3227806,5521457,8532035,13501080,15731968,16728734] .nil .nil)) (.node [113184,430348,902208,3227806,5521457,8532059,9434203,13501056,15731968] (.node [113184,430348,902208,3227806,5521457,8532059,9434179,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227806,5521457,8532059,11759815,13501056,15731968] .nil .nil))) (.node [113184,430348,902208,3228294,5521457,8532035,11083800,13546447,15731968] (.node [113184,430348,902208,3227806,5521457,8532059,13501056,13616832,15731968] (.node [113184,430348,902208,3227806,5521457,8532059,13501056,13613728,15731968] .nil .nil) (.node [113184,430348,902208,3227806,5521457,8532059,13501056,15731968,15843104] .nil .nil)) (.node [113184,902208,3227782,5689661,8827215,11083800,13501056,16010545,16465243] (.node [113184,902208,3227782,5689661,8827215,11083800,13501056,15875395,16076215] .nil .nil) (.node [113184,902208,3227782,6280573,8827215,11083800,13501056,15875395,16010545] .nil .nil)))))
noncomputable def R10bbb_q : Bool := tall (refOK cpF 10) R10bbb
#ktime R10bbb_q
def R10bb : Tree := .node [113184,430348,902208,3227806,5521457,6145137,8532035,13501080,15731968] R10bba R10bbb
noncomputable def R10bb_q : Bool := refOK cpF 10 [113184,430348,902208,3227806,5521457,6145137,8532035,13501080,15731968]
#ktime R10bb_q
def R10b : Tree := .node [113184,430348,902208,3227782,5521465,8532059,8827231,13501056,15731968] R10ba R10bb
noncomputable def R10b_q : Bool := refOK cpF 10 [113184,430348,902208,3227782,5521465,8532059,8827231,13501056,15731968]
#ktime R10b_q
def R10 : Tree := .node [113184,278528,430348,902208,3227782,5521457,8532059,13501056,15731992] R10a R10b
noncomputable def R10_q : Bool := refOK cpF 10 [113184,278528,430348,902208,3227782,5521457,8532059,13501056,15731992]
#ktime R10_q
def T11aaaaaa : Tree := (.node [24,33,113184,430348,902208,3227782,8532035,8632931,13501056,15731968] (.node [8,113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968,15814022] .nil .nil) .nil)
noncomputable def T11aaaaaa_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11aaaaaa
#ktime T11aaaaaa_q
def T11aaaaab : Tree := (.node [24,640,113184,430348,902208,3227782,5521457,5689661,8532035,15731968] .nil .nil)
noncomputable def T11aaaaab_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11aaaaab
#ktime T11aaaaab_q
def T11aaaaa : Tree := .node [24,640,113184,430348,902208,3227782,3275430,5521457,8532035,15731968] T11aaaaaa T11aaaaab
noncomputable def T11aaaaa_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [24,640,113184,430348,902208,3227782,3275430,5521457,8532035,15731968]
#ktime T11aaaaa_q
def T11aaaab : Tree := (.node [24,113184,430348,506668,902208,3227782,5521457,6145137,8532035,13501056,15731968] (.node [24,113184,113208,430348,902208,3227782,5521457,8532035,13501056,15731968,15875395] .nil .nil) (.node [24,113184,430348,506668,902208,3227782,5521457,7684279,8532035,13501056,15731968] .nil .nil))
noncomputable def T11aaaab_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11aaaab
#ktime T11aaaab_q
def T11aaaa : Tree := .node [24,113184,113208,430348,902208,3227782,5521457,8532035,13501056,15731968,15814022] T11aaaaa T11aaaab
noncomputable def T11aaaa_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [24,113184,113208,430348,902208,3227782,5521457,8532035,13501056,15731968,15814022]
#ktime T11aaaa_q
def T11aaaba : Tree := (.node [24,113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968,15875395] (.node [24,113184,430348,902208,3227782,3275430,5521457,5689661,8532035,13501056,15731968,15875395] (.node [24,113184,430348,902208,917088,3227782,5521457,8532035,13501056,13538188,15731968] .nil .nil) .nil) (.node [24,113184,430348,902208,3227782,3275430,5521457,8532035,13501056,15731968,15875395] .nil .nil))
noncomputable def T11aaaba_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11aaaba
#ktime T11aaaba_q
def T11aaabba : Tree := (.node [24,113184,430348,902208,3227782,3275430,5521457,8532035,13501080,15731968] .nil .nil)
noncomputable def T11aaabba_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11aaabba
#ktime T11aaabba_q
def T11aaabbb : Tree := (.node [24,113184,430348,902208,3227782,3275454,5521457,8532035,13501056,15731968] .nil .nil)
noncomputable def T11aaabbb_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11aaabbb
#ktime T11aaabbb_q
def T11aaabb : Tree := .node [24,113184,430348,902208,3227782,3275430,5521465,8532035,13501056,15731968] T11aaabba T11aaabbb
noncomputable def T11aaabb_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [24,113184,430348,902208,3227782,3275430,5521465,8532035,13501056,15731968]
#ktime T11aaabb_q
def T11aaab : Tree := .node [24,113184,430348,902208,3227782,3275430,5521457,8532035,13501056,15731992] T11aaaba T11aaabb
noncomputable def T11aaab_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [24,113184,430348,902208,3227782,3275430,5521457,8532035,13501056,15731992]
#ktime T11aaab_q
def T11aaa : Tree := .node [24,113184,430348,902208,917088,3227782,5521457,8532035,13501056,13513411,15731968] T11aaaa T11aaab
noncomputable def T11aaa_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [24,113184,430348,902208,917088,3227782,5521457,8532035,13501056,13513411,15731968]
#ktime T11aaa_q
def T11aabaaa : Tree := (.node [24,113184,430348,902208,3227782,5521457,8532035,8632931,13501056,15731968,15814022] (.node [24,113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968,15814022] .nil .nil) .nil)
noncomputable def T11aabaaa_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11aabaaa
#ktime T11aabaaa_q
def T11aabaab : Tree := (.node [24,113184,430348,902208,3227782,5521457,8532035,8632931,13501080,15731968] .nil .nil)
noncomputable def T11aabaab_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11aabaab
#ktime T11aabaab_q
def T11aabaa : Tree := .node [24,113184,430348,902208,3227782,5521457,8532035,8632931,13501056,15731992] T11aabaaa T11aabaab
noncomputable def T11aabaa_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [24,113184,430348,902208,3227782,5521457,8532035,8632931,13501056,15731992]
#ktime T11aabaa_q
def T11aababa : Tree := (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731992,15814022] .nil .nil)
noncomputable def T11aababa_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11aababa
#ktime T11aababa_q
def T11aababb : Tree := (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731992,15875395] .nil .nil)
noncomputable def T11aababb_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11aababb
#ktime T11aababb_q
def T11aabab : Tree := .node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731992,15814046] T11aababa T11aababb
noncomputable def T11aabab_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731992,15814046]
#ktime T11aabab_q
def T11aaba : Tree := .node [24,113184,430348,902208,3227782,5521457,8532035,8632955,13501056,15731968] T11aabaa T11aabab
noncomputable def T11aaba_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [24,113184,430348,902208,3227782,5521457,8532035,8632955,13501056,15731968]
#ktime T11aaba_q
def T11aabbaa : Tree := (.node [24,113184,430348,902208,3227782,5521457,8532035,13501080,15731968,15875395] (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15814022,15875395] .nil .nil) .nil)
noncomputable def T11aabbaa_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11aabbaa
#ktime T11aabbaa_q
def T11aabbab : Tree := (.node [24,113184,430348,902208,3227782,5521465,8532035,8632931,13501056,15731968] .nil .nil)
noncomputable def T11aabbab_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11aabbab
#ktime T11aabbab_q
def T11aabba : Tree := .node [24,113184,430348,902208,3227782,5521457,8532035,13538188,14566065,15731968] T11aabbaa T11aabbab
noncomputable def T11aabba_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [24,113184,430348,902208,3227782,5521457,8532035,13538188,14566065,15731968]
#ktime T11aabba_q
def T11aabbb : Tree := (.node [33,113184,430348,902208,3227782,5689661,8532035,8632931,11083800,13501056,15731968,15814022] (.node [24,113184,430348,902208,3227782,6145137,8532035,13501056,14566065,15731968] .nil .nil) (.node [33,113184,902208,3227782,5689661,8532035,8895343,11083800,13501056,15731968] .nil .nil))
noncomputable def T11aabbb_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11aabbb
#ktime T11aabbb_q
def T11aabb : Tree := .node [24,113184,430348,902208,3227782,5521465,8532035,13501056,15731968,15814022] T11aabba T11aabbb
noncomputable def T11aabb_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [24,113184,430348,902208,3227782,5521465,8532035,13501056,15731968,15814022]
#ktime T11aabb_q
def T11aab : Tree := .node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731992,15875419] T11aaba T11aabb
noncomputable def T11aab_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731992,15875419]
#ktime T11aab_q
def T11aa : Tree := .node [24,113184,430348,902208,3227782,5521457,5689661,8532035,8632931,13501056,15731968,15814022] T11aaa T11aab
noncomputable def T11aa_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [24,113184,430348,902208,3227782,5521457,5689661,8532035,8632931,13501056,15731968,15814022]
#ktime T11aa_q
def T11abaaa : Tree := (.node [64,113184,430348,506668,902208,3227782,5521457,7684279,8532035,11083800,13501056,15731968] (.node [64,113184,114208,430348,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [64,1024,113184,430348,3227782,3275430,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil) .nil) (.node [64,113184,430348,902208,3275430,5689661,7684279,8532035,11083800,13501056,15731968] .nil .nil))
noncomputable def T11abaaa_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11abaaa
#ktime T11abaaa_q
def T11abaaba : Tree := (.node [64,113184,431372,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def T11abaaba_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11abaaba
#ktime T11abaaba_q
def T11abaabb : Tree := (.node [67,113184,430348,902208,3227782,5521457,7684279,11083800,13501056,15731968] .nil .nil)
noncomputable def T11abaabb_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11abaabb
#ktime T11abaabb_q
def T11abaab : Tree := .node [64,114208,430348,3227782,5521457,5689661,8532035,11083800,13501056,15731968] T11abaaba T11abaabb
noncomputable def T11abaab_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [64,114208,430348,3227782,5521457,5689661,8532035,11083800,13501056,15731968]
#ktime T11abaab_q
def T11abaa : Tree := .node [64,113184,430348,1037644,3227782,5689661,7684279,8532035,11083800,13501056,15731968] T11abaaa T11abaab
noncomputable def T11abaa_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [64,113184,430348,1037644,3227782,5689661,7684279,8532035,11083800,13501056,15731968]
#ktime T11abaa_q
def T11ababaa : Tree := (.node [640,113184,430348,902208,3227782,5521457,5689661,8532035,8532675,11083800,15731968] (.node [640,113184,430348,902208,3227782,3275430,5521457,5689661,8532035,11083800,15731968,15875395] .nil .nil) .nil)
noncomputable def T11ababaa_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11ababaa
#ktime T11ababaa_q
def T11ababab : Tree := (.node [640,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,15731968] .nil .nil)
noncomputable def T11ababab_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11ababab
#ktime T11ababab_q
def T11ababa : Tree := .node [640,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968,15875395] T11ababaa T11ababab
noncomputable def T11ababa_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [640,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968,15875395]
#ktime T11ababa_q
def T11ababba : Tree := (.node [640,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,15732608] .nil .nil)
noncomputable def T11ababba_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11ababba
#ktime T11ababba_q
def T11ababbb : Tree := (.node [640,113184,430348,902208,3227782,5521457,5690301,8532035,11083800,15731968] .nil .nil)
noncomputable def T11ababbb_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11ababbb
#ktime T11ababbb_q
def T11ababb : Tree := .node [640,113184,430348,902208,3227782,5521457,5689661,8532035,11084440,15731968] T11ababba T11ababbb
noncomputable def T11ababb_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [640,113184,430348,902208,3227782,5521457,5689661,8532035,11084440,15731968]
#ktime T11ababb_q
def T11abab : Tree := .node [640,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,15731968,15875395] T11ababa T11ababb
noncomputable def T11abab_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [640,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,15731968,15875395]
#ktime T11abab_q
def T11aba : Tree := .node [67,113184,430348,902208,3227782,5689661,7684279,11083800,13501056,15731968] T11abaa T11abab
noncomputable def T11aba_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [67,113184,430348,902208,3227782,5689661,7684279,11083800,13501056,15731968]
#ktime T11aba_q
def T11abbaaaa : Tree := (.node [640,113184,430348,902208,3227782,5521457,8532035,11083800,15731968,15875395] .nil .nil)
noncomputable def T11abbaaaa_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11abbaaaa
#ktime T11abbaaaa_q
def T11abbaaab : Tree := .nil
noncomputable def T11abbaaab_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11abbaaab
#ktime T11abbaaab_q
def T11abbaaa : Tree := .node [640,113184,430348,902208,3227782,5522097,5689661,8532035,11083800,15731968] T11abbaaaa T11abbaaab
noncomputable def T11abbaaa_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [640,113184,430348,902208,3227782,5522097,5689661,8532035,11083800,15731968]
#ktime T11abbaaa_q
def T11abbaab : Tree := (.node [640,113184,430348,902208,3228294,5521457,5689661,8532035,11083800,15731968] .nil .nil)
noncomputable def T11abbaab_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11abbaab
#ktime T11abbaab_q
def T11abbaa : Tree := .node [640,113184,430348,902208,3227782,5689661,8532035,11083800,15731968,16010545] T11abbaaa T11abbaab
noncomputable def T11abbaa_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [640,113184,430348,902208,3227782,5689661,8532035,11083800,15731968,16010545]
#ktime T11abbaa_q
def T11abbaba : Tree := (.node [113184,113200,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15814022] .nil .nil)
noncomputable def T11abbaba_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11abbaba
#ktime T11abbaba_q
def T11abbabb : Tree := (.node [113184,113208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15814022] .nil .nil)
noncomputable def T11abbabb_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11abbabb
#ktime T11abbabb_q
def T11abbab : Tree := .node [113184,113208,430348,902208,3227782,3227806,5521457,8532035,13501056,15731968] T11abbaba T11abbabb
noncomputable def T11abbab_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,113208,430348,902208,3227782,3227806,5521457,8532035,13501056,15731968]
#ktime T11abbab_q
def T11abba : Tree := .node [640,113184,430348,902848,3227782,5521457,5689661,8532035,11083800,15731968] T11abbaa T11abbab
noncomputable def T11abba_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [640,113184,430348,902848,3227782,5521457,5689661,8532035,11083800,15731968]
#ktime T11abba_q
def T11abbbaa : Tree := (.node [113184,113208,430348,902208,3227782,5521457,8532035,13501056,15731992] .nil .nil)
noncomputable def T11abbbaa_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11abbbaa
#ktime T11abbbaa_q
def T11abbbab : Tree := (.node [113184,113208,430348,902208,3227782,5521465,8532035,13501056,15731968] .nil .nil)
noncomputable def T11abbbab_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11abbbab
#ktime T11abbbab_q
def T11abbba : Tree := .node [113184,113208,430348,902208,3227782,5521457,8532035,13501080,15731968] T11abbbaa T11abbbab
noncomputable def T11abbba_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,113208,430348,902208,3227782,5521457,8532035,13501080,15731968]
#ktime T11abbba_q
def T11abbbb : Tree := (.node [113184,113444,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968,15814022] (.node [113184,113312,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968,15875395] .nil .nil) (.node [113184,114208,430348,902208,3227782,5521457,7684279,8532035,11083800,13501056,15731968] .nil .nil))
noncomputable def T11abbbb_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11abbbb
#ktime T11abbbb_q
def T11abbb : Tree := .node [113184,113208,430348,902208,3227806,5521457,8532035,13501056,15731968] T11abbba T11abbbb
noncomputable def T11abbb_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,113208,430348,902208,3227806,5521457,8532035,13501056,15731968]
#ktime T11abbb_q
def T11abb : Tree := .node [113184,113208,430348,902208,3227782,5521457,8532035,13501056,15731968,15731992] T11abba T11abbb
noncomputable def T11abb_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,113208,430348,902208,3227782,5521457,8532035,13501056,15731968,15731992]
#ktime T11abb_q
def T11ab : Tree := .node [640,113184,430348,902208,3227782,5521457,8532035,8827215,11083800,15731968] T11aba T11abb
noncomputable def T11ab_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [640,113184,430348,902208,3227782,5521457,8532035,8827215,11083800,15731968]
#ktime T11ab_q
def T11a : Tree := .node [49,113184,430348,902208,3227782,8532035,8632931,11083800,13501056,15731968] T11aa T11ab
noncomputable def T11a_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [49,113184,430348,902208,3227782,8532035,8632931,11083800,13501056,15731968]
#ktime T11a_q
def T11baaaa : Tree := (.node [113184,430348,506668,902208,917088,3227782,5521457,7684279,8532035,11083800,13501056,15731968] (.node [113184,430348,430476,902208,3227782,5521457,8532035,11083800,13501056,15731968,16010545] (.node [113184,327716,506668,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] .nil .nil) .nil) (.node [113184,430348,506668,902208,1037644,3227782,5521457,7684279,8532035,11083800,13501056,15731968] .nil .nil))
noncomputable def T11baaaa_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11baaaa
#ktime T11baaaa_q
def T11baaab : Tree := (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968,16076215] (.node [113184,430348,506668,902208,3227782,5521457,7684279,8532035,11083800,13501056,15731968,15875395] .nil .nil) (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15732032] .nil .nil))
noncomputable def T11baaab_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11baaab
#ktime T11baaab_q
def T11baaa : Tree := .node [113184,430348,506668,902208,1048428,3227782,5521457,7684279,8532035,11083800,13501056,15731968] T11baaaa T11baaab
noncomputable def T11baaa_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,430348,506668,902208,1048428,3227782,5521457,7684279,8532035,11083800,13501056,15731968]
#ktime T11baaa_q
def T11baaba : Tree := (.node [113184,430348,506668,902208,3227782,5689661,6145137,7684279,8532035,11083800,13501056,15731968] (.node [113184,430348,506668,902208,3227782,5521521,8532035,11083800,13501056,15731968] (.node [113184,430348,506668,902208,3227782,5521461,7684279,8532035,11083800,13501056,15731968] .nil .nil) .nil) (.node [113184,430348,506668,902208,3227782,5689661,7684279,8242423,8532035,11083800,13501056,15731968] .nil .nil))
noncomputable def T11baaba_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11baaba
#ktime T11baaba_q
def T11baabb : Tree := (.node [113184,430348,902208,3227782,3275430,5521457,5689661,8532035,11083800,13501056,15732032] (.node [113184,430348,507692,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,3275430,5521521,5689661,8532035,11083800,13501056,15731968] .nil .nil))
noncomputable def T11baabb_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11baabb
#ktime T11baabb_q
def T11baab : Tree := .node [113184,430348,506668,902208,3227846,5521457,8532035,11083800,13501056,15731968] T11baaba T11baabb
noncomputable def T11baab_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,430348,506668,902208,3227846,5521457,8532035,11083800,13501056,15731968]
#ktime T11baab_q
def T11baa : Tree := .node [113184,430348,506668,902208,3227782,5521457,8533059,11083800,13501056,15731968] T11baaa T11baab
noncomputable def T11baa_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,430348,506668,902208,3227782,5521457,8533059,11083800,13501056,15731968]
#ktime T11baa_q
def T11babaaa : Tree := (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15732480,15875907] (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15732480,15875395] .nil .nil) .nil)
noncomputable def T11babaaa_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11babaaa
#ktime T11babaaa_q
def T11babaab : Tree := (.node [113184,430348,902208,3227782,5521457,5689661,8632931,11083800,13501056,15814022,15875395] .nil .nil)
noncomputable def T11babaab_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11babaab
#ktime T11babaab_q
def T11babaa : Tree := .node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13538188,15732480] T11babaaa T11babaab
noncomputable def T11babaa_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13538188,15732480]
#ktime T11babaa_q
def T11babab : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968,16076215] (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,11254395,13501056,15731968,15814022] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731976] .nil .nil))
noncomputable def T11babab_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11babab
#ktime T11babab_q
def T11baba : Tree := .node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,11123256,13501056,15731968,15814022] T11babaa T11babab
noncomputable def T11baba_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,11123256,13501056,15731968,15814022]
#ktime T11baba_q
def T11babbaa : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,8632947,11083800,13501056,15731968] .nil .nil)
noncomputable def T11babbaa_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11babbaa
#ktime T11babbaa_q
def T11babbab : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976,15814022] .nil .nil)
noncomputable def T11babbab_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11babbab
#ktime T11babbab_q
def T11babba : Tree := .node [113184,430348,902208,3227782,5521457,8532035,8632955,11083800,13501056,15731968] T11babbaa T11babbab
noncomputable def T11babba_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,430348,902208,3227782,5521457,8532035,8632955,11083800,13501056,15731968]
#ktime T11babba_q
def T11babbba : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992,15814022] .nil .nil)
noncomputable def T11babbba_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11babbba
#ktime T11babbba_q
def T11babbbb : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480,16010545] .nil .nil)
noncomputable def T11babbbb_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11babbbb
#ktime T11babbbb_q
def T11babbb : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992,15814046] T11babbba T11babbbb
noncomputable def T11babbb_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992,15814046]
#ktime T11babbb_q
def T11babb : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976,15814030] T11babba T11babbb
noncomputable def T11babb_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976,15814030]
#ktime T11babb_q
def T11bab : Tree := .node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731992] T11baba T11babb
noncomputable def T11bab_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731992]
#ktime T11bab_q
def T11ba : Tree := .node [113184,430348,902208,3227782,3275430,5689661,8532035,11083800,13501056,15875395,16010545] T11baa T11bab
noncomputable def T11ba_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,430348,902208,3227782,3275430,5689661,8532035,11083800,13501056,15875395,16010545]
#ktime T11ba_q
def T11bbaaaa : Tree := (.node [113184,430348,902208,3227782,5521465,8532035,8632931,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8532059,13501056,15731992] .nil .nil) .nil)
noncomputable def T11bbaaaa_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11bbaaaa
#ktime T11bbaaaa_q
def T11bbaaab : Tree := (.node [113184,430348,902208,3227782,5521465,8532059,13501056,15731968] .nil .nil)
noncomputable def T11bbaaab_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11bbaaab
#ktime T11bbaaab_q
def T11bbaaa : Tree := .node [113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968,15814022] T11bbaaaa T11bbaaab
noncomputable def T11bbaaa_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968,15814022]
#ktime T11bbaaa_q
def T11bbaaba : Tree := (.node [113184,430348,902208,3227782,5521521,7684343,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def T11bbaaba_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11bbaaba
#ktime T11bbaaba_q
def T11bbaabb : Tree := (.node [113184,430348,902208,3227782,5689661,7684279,8532035,8632931,11083800,13501056,15731968,15814022] .nil .nil)
noncomputable def T11bbaabb_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11bbaabb
#ktime T11bbaabb_q
def T11bbaab : Tree := .node [113184,430348,902208,3227782,5521969,5689661,8532035,11083800,13538188,15731968] T11bbaaba T11bbaabb
noncomputable def T11bbaab_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,430348,902208,3227782,5521969,5689661,8532035,11083800,13538188,15731968]
#ktime T11bbaab_q
def T11bbaa : Tree := .node [113184,430348,902208,3227782,5521521,7684279,8532035,11083800,13501056,15731968] T11bbaaa T11bbaab
noncomputable def T11bbaa_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,430348,902208,3227782,5521521,7684279,8532035,11083800,13501056,15731968]
#ktime T11bbaa_q
def T11bbaba : Tree := (.node [113184,430348,902208,3227782,5689661,7684343,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5689661,7684279,8632931,11083800,13501056,15731968,15875395] (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15814022,15875395] .nil .nil) .nil) (.node [113184,430348,902208,3227782,5689661,8532035,8632931,11083800,13501056,15731968,15814022,16076215] .nil .nil))
noncomputable def T11bbaba_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11bbaba
#ktime T11bbaba_q
def T11bbabba : Tree := (.node [113184,430348,902208,3227782,5689661,8532035,8632931,11083800,13501056,15731968,16076215] .nil .nil)
noncomputable def T11bbabba_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11bbabba
#ktime T11bbabba_q
def T11bbabbb : Tree := (.node [113184,430348,902208,3227782,5689661,8532035,8632931,11083833,13501056,15731968] .nil .nil)
noncomputable def T11bbabbb_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11bbabbb
#ktime T11bbabbb_q
def T11bbabb : Tree := .node [113184,430348,902208,3227782,5689661,8532035,8632931,11083800,13501056,15732001] T11bbabba T11bbabbb
noncomputable def T11bbabb_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,430348,902208,3227782,5689661,8532035,8632931,11083800,13501056,15732001]
#ktime T11bbabb_q
def T11bbab : Tree := .node [113184,430348,902208,3227782,5689661,8532035,8632931,11083800,13501056,15731968,15814022,16605241] T11bbaba T11bbabb
noncomputable def T11bbab_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,430348,902208,3227782,5689661,8532035,8632931,11083800,13501056,15731968,15814022,16605241]
#ktime T11bbab_q
def T11bba : Tree := .node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15732032] T11bbaa T11bbab
noncomputable def T11bba_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15732032]
#ktime T11bba_q
def T11bbbaaa : Tree := (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15875395,16010545,16666545] (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15732480,16011057] .nil .nil) .nil)
noncomputable def T11bbbaaa_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11bbbaaa
#ktime T11bbbaaa_q
def T11bbbaab : Tree := (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13538188,14566065,15731968,16010545] .nil .nil)
noncomputable def T11bbbaab_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11bbbaab
#ktime T11bbbaab_q
def T11bbbaa : Tree := .node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15875395,16076215] T11bbbaaa T11bbbaab
noncomputable def T11bbbaa_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15875395,16076215]
#ktime T11bbbaa_q
def T11bbbab : Tree := (.node [113184,430348,902208,3227806,5521457,8532035,13501080,15731968] (.node [113184,430348,902208,3227782,5689661,8632931,11083800,13501056,15875395,16010545] .nil .nil) (.node [113184,430348,902208,3227806,5521457,8532059,13501056,15731968] .nil .nil))
noncomputable def T11bbbab_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11bbbab
#ktime T11bbbab_q
def T11bbba : Tree := .node [113184,430348,902208,3227782,5689661,8532035,11083800,13538188,15731968,16010545,16666545] T11bbbaa T11bbbab
noncomputable def T11bbba_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,430348,902208,3227782,5689661,8532035,11083800,13538188,15731968,16010545,16666545]
#ktime T11bbba_q
def T11bbbba : Tree := (.node [113184,506668,902208,1037644,3227782,5689661,7684279,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3275430,5521457,5689661,8532035,11083800,13501056,15814022,15875395] .nil .nil) (.node [113184,506668,902208,1048428,3227782,5689661,7684279,8532035,11083800,13501056,15731968] .nil .nil))
noncomputable def T11bbbba_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11bbbba
#ktime T11bbbba_q
def T11bbbbba : Tree := (.node [113184,506668,902208,3227782,5689661,8532035,11083800,13501056,15731968,16076215] .nil .nil)
noncomputable def T11bbbbba_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11bbbbba
#ktime T11bbbbba_q
def T11bbbbbb : Tree := (.node [113184,902208,3227782,5689661,8827215,11083800,13501056,15875395,16010545] .nil .nil)
noncomputable def T11bbbbbb_q : Bool := tall (expFast false (RP PR T10 R10 10) T10 10) T11bbbbbb
#ktime T11bbbbbb_q
def T11bbbbb : Tree := .node [113184,506668,902208,3227782,5689661,8532035,11083800,13501056,15875395,16010545] T11bbbbba T11bbbbbb
noncomputable def T11bbbbb_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,506668,902208,3227782,5689661,8532035,11083800,13501056,15875395,16010545]
#ktime T11bbbbb_q
def T11bbbb : Tree := .node [113184,506668,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968,15875395] T11bbbba T11bbbbb
noncomputable def T11bbbb_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,506668,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968,15875395]
#ktime T11bbbb_q
def T11bbb : Tree := .node [113184,430348,902208,3228294,5521457,5689661,8532035,11083800,13538188,15731968] T11bbba T11bbbb
noncomputable def T11bbb_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,430348,902208,3228294,5521457,5689661,8532035,11083800,13538188,15731968]
#ktime T11bbb_q
def T11bb : Tree := .node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15732480,16010545] T11bba T11bbb
noncomputable def T11bb_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15732480,16010545]
#ktime T11bb_q
def T11b : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480,16011057] T11ba T11bb
noncomputable def T11b_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480,16011057]
#ktime T11b_q
def T11 : Tree := .node [113184,114208,430348,3227782,5521457,5689661,6145137,8532035,11083800,13501056,15731968] T11a T11b
noncomputable def T11_q : Bool := expFast false (RP PR T10 R10 10) T10 10 [113184,114208,430348,3227782,5521457,5689661,6145137,8532035,11083800,13501056,15731968]
#ktime T11_q
def R11aaaaa : Tree := (.node [1,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480] (.node [1,24,113184,430364,902208,3227782,5521457,8532035,13501056,15731968] (.node [1,24,113184,430348,902208,3227782,8532035,13501056,14566065,15731968] (.node [1,24,113184,430348,902208,3227782,5521457,8532059,13501056,15731968] (.node [1,24,113184,430348,902208,3227782,5521457,8532035,13501080,15731968] (.node [1,24,113184,430348,902208,3227782,5521457,8532035,13501056,15731992] .nil .nil) .nil) (.node [1,24,113184,430348,902208,3227782,5521465,8532035,13501056,15731968] .nil .nil)) (.node [1,24,113184,430348,902208,3227806,5521457,8532035,13501056,15731968] (.node [1,24,113184,430348,902208,3227782,8532035,13501056,15731968,16010545] .nil .nil) (.node [1,24,113184,430348,902232,3227782,5521457,8532035,13501056,15731968] .nil .nil))) (.node [1,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [1,640,113184,430348,902208,3227782,5521457,8532035,11083800,15731968] (.node [1,24,113208,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil) (.node [1,1088,113184,430348,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [1,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992] (.node [1,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976] .nil .nil) (.node [1,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032] .nil .nil)))) (.node [1,113184,430348,902208,3227790,5521457,8532035,11083800,13501056,15731968] (.node [1,113184,430348,902208,3227782,5521457,8533059,11083800,13501056,15731968] (.node [1,113184,430348,902208,3227782,5521457,8532059,11083800,13501056,15731968] (.node [1,113184,430348,902208,3227782,5521457,8532051,11083800,13501056,15731968] .nil .nil) (.node [1,113184,430348,902208,3227782,5521457,8532163,11083800,13501056,15731968] .nil .nil)) (.node [1,113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968] (.node [1,113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968] .nil .nil) (.node [1,113184,430348,902208,3227782,5521969,8532035,11083800,13501056,15731968] .nil .nil))) (.node [1,113184,430364,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [1,113184,430348,902208,3227846,5521457,8532035,11083800,13501056,15731968] (.node [1,113184,430348,902208,3227806,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [1,113184,430348,902208,3228294,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [1,113184,431372,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [1,113184,430476,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [1,113200,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)))))
noncomputable def R11aaaaa_q : Bool := tall (refOK cpF 11) R11aaaaa
#ktime R11aaaaa_q
def R11aaaab : Tree := (.node [2,113184,430348,902208,3227782,5521457,8532163,11083800,13501056,15731968] (.node [2,640,113184,430348,902208,3227782,5521457,8532035,11083800,15731968] (.node [2,24,113184,430348,902208,3227782,5521457,8532035,13501056,15731992] (.node [1,114208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [1,113312,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [2,24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil)) (.node [2,24,113184,430348,902208,3227782,5521457,8532059,13501056,15731968] (.node [2,24,113184,430348,902208,3227782,5521457,8532035,13501080,15731968] .nil .nil) (.node [2,24,113184,430348,902208,3227782,5521465,8532035,13501056,15731968] .nil .nil))) (.node [2,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032] (.node [2,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976] (.node [2,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [2,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992] .nil .nil)) (.node [2,113184,430348,902208,3227782,5521457,8532051,11083800,13501056,15731968] (.node [2,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480] .nil .nil) (.node [2,113184,430348,902208,3227782,5521457,8532059,11083800,13501056,15731968] .nil .nil)))) (.node [3,113184,430348,902208,3227782,5521461,8532035,11083800,13501056,15731968] (.node [2,113184,430348,902208,3227782,5521969,8532035,11083800,13501056,15731968] (.node [2,113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968] (.node [2,113184,430348,902208,3227782,5521457,8533059,11083800,13501056,15731968] .nil .nil) (.node [2,113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968] .nil .nil)) (.node [3,64,113184,430348,902208,3227782,5521457,11083800,13501056,15731968] (.node [3,24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil) (.node [3,113184,430348,902208,3227782,5521457,11083800,13501056,15731968,15875395] .nil .nil))) (.node [8,24,113184,430348,902208,3227782,5521457,8532059,13501056,15731968] (.node [8,24,113184,430348,902208,3227782,5521457,8532035,13501056,15731992] (.node [8,24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil) (.node [8,24,113184,430348,902208,3227782,5521457,8532035,13501080,15731968] .nil .nil)) (.node [8,260,113184,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [8,24,113184,430348,902208,3227782,5521465,8532035,13501056,15731968] .nil .nil) (.node [8,640,113184,430348,902208,3227782,5521457,8532035,11083800,15731968] .nil .nil)))))
noncomputable def R11aaaab_q : Bool := tall (refOK cpF 11) R11aaaab
#ktime R11aaaab_q
def R11aaaa : Tree := .node [1,113208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] R11aaaaa R11aaaab
noncomputable def R11aaaa_q : Bool := refOK cpF 11 [1,113208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime R11aaaa_q
def R11aaaba : Tree := (.node [8,113184,430476,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [8,113184,430348,902208,3227782,5521457,8532051,11083800,13501056,15731968] (.node [8,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992] (.node [8,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [8,113184,113208,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil) (.node [8,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976] .nil .nil)) (.node [8,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480] (.node [8,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032] .nil .nil) (.node [8,113184,430348,902208,3227782,5521457,8532035,11254395,13501056,15731968] .nil .nil))) (.node [8,113184,430348,902208,3227782,5521457,8532163,11083800,13501056,15731968] (.node [8,113184,430348,902208,3227782,5521457,8532059,11083800,13501056,15731968] (.node [8,113184,430348,902208,3227782,5521457,8532051,13501056,15731968] .nil .nil) (.node [8,113184,430348,902208,3227782,5521457,8532059,13501056,15731968] .nil .nil)) (.node [8,113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968] (.node [8,113184,430348,902208,3227782,5521457,8533059,11083800,13501056,15731968] .nil .nil) (.node [8,113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968] .nil .nil)))) (.node [24,33,113184,430348,902208,3227782,5689661,8532035,13501056,15731968] (.node [12,113184,430348,902208,3227782,5521457,8532035,11123256,13501056,15731968] (.node [12,24,113184,430348,902208,3227806,5521457,8532035,13501056,15731968] (.node [12,24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil) (.node [12,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [12,113184,430348,902208,3227806,5521457,8532035,11083800,13501056,15731968] (.node [12,113184,430348,902208,3227790,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [24,33,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil))) (.node [24,64,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,33,113184,430348,902208,3227782,8532035,13501056,15731968] (.node [24,33,113184,430348,902208,3227782,8532035,11083800,13501056,15731968] .nil .nil) (.node [24,64,1024,113184,430348,3227782,5521457,8532035,13501056,15731968] .nil .nil)) (.node [24,64,113184,430348,902208,3227782,5521457,8532035,13501080,15731968] (.node [24,64,113184,430348,902208,3227782,5521457,8532035,13501056,15731992] .nil .nil) (.node [24,64,113184,430348,902208,3227782,5521457,8532059,13501056,15731968] .nil .nil)))))
noncomputable def R11aaaba_q : Bool := tall (refOK cpF 11) R11aaaba
#ktime R11aaaba_q
def R11aaabb : Tree := (.node [24,12288,113184,430348,902208,3227782,5521465,8532035,13501056,15731968] (.node [24,66,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,64,113184,430348,1037644,3227782,5521457,8532035,13501056,15731968] (.node [24,64,113184,430348,902232,3227782,5521457,8532035,13501056,15731968] (.node [24,64,113184,430348,902208,3227806,5521457,8532035,13501056,15731968] .nil .nil) (.node [24,64,113184,430348,917088,3227782,5521457,8532035,13501056,15731968] .nil .nil)) (.node [24,64,113208,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,64,113184,430364,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil) (.node [24,65,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil))) (.node [24,12288,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,640,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,640,113184,430348,902208,3227782,5521457,8532035,11083800,15731968] .nil .nil) (.node [24,640,113184,430348,902208,3227782,5521457,8532035,15731968] .nil .nil)) (.node [24,12288,113184,430348,902208,3227782,5521457,8532035,13501080,15731968] (.node [24,12288,113184,430348,902208,3227782,5521457,8532035,13501056,15731992] .nil .nil) (.node [24,12288,113184,430348,902208,3227782,5521457,8532059,13501056,15731968] .nil .nil)))) (.node [24,36864,113184,430348,902208,3227806,5521457,8532035,13501056,15731968] (.node [24,36864,113184,430348,902208,3227782,5521457,8532035,13501056,15731992] (.node [24,12290,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,12288,113184,430364,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil) (.node [24,12352,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil)) (.node [24,36864,113184,430348,902208,3227782,5521457,8532059,13501056,15731968] (.node [24,36864,113184,430348,902208,3227782,5521457,8532035,13501080,15731968] .nil .nil) (.node [24,36864,113184,430348,902208,3227782,5521465,8532035,13501056,15731968] .nil .nil))) (.node [24,36868,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,36864,113184,430364,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,36864,113184,430348,902232,3227782,5521457,8532035,13501056,15731968] .nil .nil) (.node [24,36864,113208,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil)) (.node [24,36872,113208,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,36872,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil) (.node [24,37376,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil)))))
noncomputable def R11aaabb_q : Bool := tall (refOK cpF 11) R11aaabb
#ktime R11aaabb_q
def R11aaab : Tree := .node [24,64,113184,430348,902208,3227782,5521465,8532035,13501056,15731968] R11aaaba R11aaabb
noncomputable def R11aaab_q : Bool := refOK cpF 11 [24,64,113184,430348,902208,3227782,5521465,8532035,13501056,15731968]
#ktime R11aaab_q
def R11aaa : Tree := .node [8,113184,113200,430348,902208,3227782,5521457,8532035,13501056,15731968] R11aaaa R11aaab
noncomputable def R11aaa_q : Bool := refOK cpF 11 [8,113184,113200,430348,902208,3227782,5521457,8532035,13501056,15731968]
#ktime R11aaa_q
def R11aabaa : Tree := (.node [24,81920,113208,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,81920,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,65536,113184,430348,902208,3227806,5521457,8532035,13501056,15731968] (.node [24,65536,113184,430348,902208,3227782,5521457,8532035,13501080,15731968] (.node [24,65536,113184,430348,902208,3227782,5521457,8532035,13501056,15731992] (.node [24,65536,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil) .nil) (.node [24,65536,113184,430348,902208,3227782,5521465,8532035,13501056,15731968] .nil .nil)) (.node [24,65538,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,65536,113184,430348,902232,3227782,5521457,8532035,13501056,15731968] .nil .nil) (.node [24,65540,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil))) (.node [24,81920,113184,430348,902208,3227782,5521465,8532035,13501056,15731968] (.node [24,81920,113184,430348,902208,3227782,5521457,8532035,13501080,15731968] (.node [24,81920,113184,430348,902208,3227782,5521457,8532035,13501056,15731992] .nil .nil) (.node [24,81920,113184,430348,902208,3227782,5521457,8532059,13501056,15731968] .nil .nil)) (.node [24,81920,113184,430348,902232,3227782,5521457,8532035,13501056,15731968] (.node [24,81920,113184,430348,902208,3227806,5521457,8532035,13501056,15731968] .nil .nil) (.node [24,81920,113184,430364,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil)))) (.node [24,113184,113208,430348,902208,3227806,5521457,8532035,13501056,15731968] (.node [24,113184,113208,430348,902208,3227782,5521457,8532035,13501056,15731992] (.node [24,82944,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,81924,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil) (.node [24,102400,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil)) (.node [24,113184,113208,430348,902208,3227782,5521457,8532059,13501056,15731968] (.node [24,113184,113208,430348,902208,3227782,5521457,8532035,13501080,15731968] .nil .nil) (.node [24,113184,113208,430348,902208,3227782,5521465,8532035,13501056,15731968] .nil .nil))) (.node [24,113184,114208,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,113184,113208,430364,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,113184,113208,430348,902232,3227782,5521457,8532035,13501056,15731968] .nil .nil) (.node [24,113184,113312,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil)) (.node [24,113184,167936,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,113184,114688,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil) (.node [24,113184,167969,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil)))))
noncomputable def R11aabaa_q : Bool := tall (refOK cpF 11) R11aabaa
#ktime R11aabaa_q
def R11aabab : Tree := (.node [24,113184,344064,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,113184,278528,430348,902208,3227782,5521465,8532035,13501056,15731968] (.node [24,113184,278528,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,113184,262145,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,113184,262144,430348,902208,3227782,5521457,8532035,13501080,15731968] .nil .nil) (.node [24,113184,262152,430348,902208,3227782,5521465,8532035,13501056,15731968] .nil .nil)) (.node [24,113184,278528,430348,902208,3227782,5521457,8532035,13501080,15731968] (.node [24,113184,278528,430348,902208,3227782,5521457,8532035,13501056,15731992] .nil .nil) (.node [24,113184,278528,430348,902208,3227782,5521457,8532059,13501056,15731968] .nil .nil))) (.node [24,113184,278560,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,113184,278528,430364,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,113184,278528,430348,902208,3227806,5521457,8532035,13501056,15731968] .nil .nil) (.node [24,113184,278544,430348,902232,3227782,5521457,8532035,13501056,15731968] .nil .nil)) (.node [24,113184,294912,430348,902208,3227806,5521457,8532035,13501056,15731968] (.node [24,113184,279552,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil) (.node [24,113184,299008,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil)))) (.node [24,113184,430348,506668,902208,3227782,5521465,8532035,13501056,15731968] (.node [24,113184,430348,430364,902208,3227782,5521465,8532035,13501056,15731968] (.node [24,113184,430348,430364,902208,3227782,5521457,8532035,13501080,15731968] (.node [24,113184,430348,430364,902208,3227782,5521457,8532035,13501056,15731992] .nil .nil) (.node [24,113184,430348,430364,902208,3227782,5521457,8532059,13501056,15731968] .nil .nil)) (.node [24,113184,430348,506668,902208,3227782,5521457,8532035,13501080,15731968] (.node [24,113184,430348,506668,902208,3227782,5521457,8532035,13501056,15731992] .nil .nil) (.node [24,113184,430348,506668,902208,3227782,5521457,8532059,13501056,15731968] .nil .nil))) (.node [24,113184,430348,786432,902208,3227782,5521457,8532035,13501056,15731992] (.node [24,113184,430348,506668,902232,3227782,5521457,8532035,13501056,15731968] (.node [24,113184,430348,506668,902208,3227806,5521457,8532035,13501056,15731968] .nil .nil) (.node [24,113184,430348,506684,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil)) (.node [24,113184,430348,786432,902208,3227782,5521465,8532035,13501056,15731968] (.node [24,113184,430348,786432,902208,3227782,5521457,8532035,13501080,15731968] .nil .nil) (.node [24,113184,430348,786496,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil)))))
noncomputable def R11aabab_q : Bool := tall (refOK cpF 11) R11aabab
#ktime R11aabab_q
def R11aaba : Tree := .node [24,113184,262144,430348,902208,3227782,5521457,8532035,13501056,15731992] R11aabaa R11aabab
noncomputable def R11aaba_q : Bool := refOK cpF 11 [24,113184,262144,430348,902208,3227782,5521457,8532035,13501056,15731992]
#ktime R11aaba_q
def R11aabba : Tree := (.node [24,113184,430348,902208,1037660,3227782,5521457,8532035,13501056,15731968] (.node [24,113184,430348,902208,917088,3227782,5521465,8532035,13501056,15731968] (.node [24,113184,430348,902208,902232,3227806,5521457,8532035,13501056,15731968] (.node [24,113184,430348,902208,902232,3227782,5521457,8532035,13501080,15731968] (.node [24,113184,430348,902208,902232,3227782,5521457,8532035,13501056,15731992] .nil .nil) (.node [24,113184,430348,902208,902232,3227782,5521465,8532035,13501056,15731968] .nil .nil)) (.node [24,113184,430348,902208,917088,3227782,5521457,8532035,13501080,15731968] (.node [24,113184,430348,902208,917088,3227782,5521457,8532035,13501056,15731992] .nil .nil) (.node [24,113184,430348,902208,917088,3227782,5521457,8532059,13501056,15731968] .nil .nil))) (.node [24,113184,430348,902208,1037644,3227782,5521457,8532035,13501080,15731968] (.node [24,113184,430348,902208,917112,3227782,5521457,8532035,13501056,15731968] (.node [24,113184,430348,902208,917088,3227806,5521457,8532035,13501056,15731968] .nil .nil) (.node [24,113184,430348,902208,1037644,3227782,5521457,8532035,13501056,15731992] .nil .nil)) (.node [24,113184,430348,902208,1037644,3227782,5521465,8532035,13501056,15731968] (.node [24,113184,430348,902208,1037644,3227782,5521457,8532059,13501056,15731968] .nil .nil) (.node [24,113184,430348,902208,1037644,3227806,5521457,8532035,13501056,15731968] .nil .nil)))) (.node [24,113184,430348,902208,3227782,3658142,5521457,8532035,13501056,15731968] (.node [24,113184,430348,902208,3227782,3658126,5521457,8532035,13501056,15731992] (.node [24,113184,430348,902208,1101860,3227782,5521457,8532035,13501056,15731968] (.node [24,113184,430348,902208,1048428,3227782,5521457,8532035,13501056,15731968] .nil .nil) (.node [24,113184,430348,902208,2170880,3227782,5521457,8532035,13501056,15731968] .nil .nil)) (.node [24,113184,430348,902208,3227782,3658126,5521457,8532059,13501056,15731968] (.node [24,113184,430348,902208,3227782,3658126,5521457,8532035,13501080,15731968] .nil .nil) (.node [24,113184,430348,902208,3227782,3658126,5521465,8532035,13501056,15731968] .nil .nil))) (.node [24,113184,430348,902208,3227782,4183502,5521457,8532035,13501056,15731968] (.node [24,113184,430348,902208,3227782,4048070,5521465,8532035,13501056,15731968] (.node [24,113184,430348,902208,3227782,3668910,5521457,8532035,13501056,15731968] .nil .nil) (.node [24,113184,430348,902208,3227782,4062950,5521457,8532035,13501056,15731968] .nil .nil)) (.node [24,113184,430348,902208,3227782,5521457,5689661,8532035,13501056,15732480] (.node [24,113184,430348,902208,3227782,5521457,5689661,8532035,13501056,15732032] .nil .nil) (.node [24,113184,430348,902208,3227782,5521457,5765949,8532035,13501056,15731968] .nil .nil)))))
noncomputable def R11aabba_q : Bool := tall (refOK cpF 11) R11aabba
#ktime R11aabba_q
def R11aabbb : Tree := (.node [24,113184,430348,902208,3227782,5521457,8532035,12054991,13501056,15731968] (.node [24,113184,430348,902208,3227782,5521457,8532035,9436771,13501056,15731968] (.node [24,113184,430348,902208,3227782,5521457,8532035,9434179,13501056,15731992] (.node [24,113184,430348,902208,3227782,5521457,8462336,8532035,13501056,15731968] (.node [24,113184,430348,902208,3227782,5521457,7863231,8532035,13501056,15731968] .nil .nil) (.node [24,113184,430348,902208,3227782,5521457,8532035,8895343,13501056,15731968] .nil .nil)) (.node [24,113184,430348,902208,3227782,5521457,8532035,9434203,13501056,15731968] (.node [24,113184,430348,902208,3227782,5521457,8532035,9434179,13501080,15731968] .nil .nil) (.node [24,113184,430348,902208,3227782,5521457,8532035,9434447,13501056,15731968] .nil .nil))) (.node [24,113184,430348,902208,3227782,5521457,8532035,11759815,13501056,15731992] (.node [24,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480] (.node [24,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032] .nil .nil) (.node [24,113184,430348,902208,3227782,5521457,8532035,11254395,13501056,15731968] .nil .nil)) (.node [24,113184,430348,902208,3227782,5521457,8532035,11759839,13501056,15731968] (.node [24,113184,430348,902208,3227782,5521457,8532035,11759815,13501080,15731968] .nil .nil) (.node [24,113184,430348,902208,3227782,5521457,8532035,11795175,13501056,15731968] .nil .nil)))) (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,14154355,15731968] (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,13616832,15731992] (.node [24,113184,430348,902208,3227782,5521457,8532035,12580039,13501056,15731968] (.node [24,113184,430348,902208,3227782,5521457,8532035,12188350,13501056,15731968] .nil .nil) (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,13613728,15731992] .nil .nil)) (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,13629123,15731968] (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,13621196,15731968] .nil .nil) (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,14053491,15731992] .nil .nil))) (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968,16775846] (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,14566065,15731992] (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,14154623,15731968] .nil .nil) (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,14677107,15731968] .nil .nil)) (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731992,15843128] (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731992,15843104] .nil .nil) (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731992,16010545] .nil .nil)))))
noncomputable def R11aabbb_q : Bool := tall (refOK cpF 11) R11aabbb
#ktime R11aabbb_q
def R11aabb : Tree := .node [24,113184,430348,902208,3227782,5521457,6280573,8532035,13501056,15731968] R11aabba R11aabbb
noncomputable def R11aabb_q : Bool := refOK cpF 11 [24,113184,430348,902208,3227782,5521457,6280573,8532035,13501056,15731968]
#ktime R11aabb_q
def R11aab : Tree := .node [24,113184,430348,802816,902208,3227782,5521457,8532035,13501056,15731968] R11aaba R11aabb
noncomputable def R11aab_q : Bool := refOK cpF 11 [24,113184,430348,802816,902208,3227782,5521457,8532035,13501056,15731968]
#ktime R11aab_q
def R11aa : Tree := .node [24,45056,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] R11aaa R11aab
noncomputable def R11aa_q : Bool := refOK cpF 11 [24,45056,113184,430348,902208,3227782,5521457,8532035,13501056,15731968]
#ktime R11aa_q
def R11abaaaa : Tree := (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15732480] (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731992,16650112] (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731992,16633152] (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731992,16162076] (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731992,16162060] .nil .nil) .nil) (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731992,16633176] .nil .nil)) (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731992,16728710] (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731992,16650136] .nil .nil) (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15732032] .nil .nil))) (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15843104,16650112] (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15814022,16650112] (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15814022,16162060] .nil .nil) (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15843104,16010545] .nil .nil)) (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15875395,16633152] (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15875395,16010545] .nil .nil) (.node [24,113184,430348,902208,3227782,5521457,8532035,13501080,13513411,15731968] .nil .nil))))
noncomputable def R11abaaaa_q : Bool := tall (refOK cpF 11) R11abaaaa
#ktime R11abaaaa_q
def R11abaaab : Tree := (.node [24,113184,430348,902208,3227782,5521457,8532035,13513411,14566065,15731968] (.node [24,113184,430348,902208,3227782,5521457,8532035,13501080,13616856,15731968] (.node [24,113184,430348,902208,3227782,5521457,8532035,13501080,13538204,15731968] (.node [24,113184,430348,902208,3227782,5521457,8532035,13501080,13538188,15731968] .nil .nil) (.node [24,113184,430348,902208,3227782,5521457,8532035,13501080,13613752,15731968] .nil .nil)) (.node [24,113184,430348,902208,3227782,5521457,8532035,13501080,15731992] (.node [24,113184,430348,902208,3227782,5521457,8532035,13501080,14053491,15731968] .nil .nil) (.node [24,113184,430348,902208,3227782,5521457,8532035,13513411,13616832,15731968] .nil .nil))) (.node [24,113184,430348,902208,3227782,5521457,8532059,13501056,15731992] (.node [24,113184,430348,902208,3227782,5521457,8532035,13513411,15731968,16728710] (.node [24,113184,430348,902208,3227782,5521457,8532035,13513411,15731968,16650112] .nil .nil) (.node [24,113184,430348,902208,3227782,5521457,8532035,13538188,15731968,16728710] .nil .nil)) (.node [24,113184,430348,902208,3227782,5521465,6145137,8532035,13501056,15731968] (.node [24,113184,430348,902208,3227782,5521465,5634617,8532035,13501056,15731968] .nil .nil) (.node [24,113184,430348,902208,3227782,5521465,6145145,8532035,13501056,15731968] .nil .nil))))
noncomputable def R11abaaab_q : Bool := tall (refOK cpF 11) R11abaaab
#ktime R11abaaab_q
def R11abaaa : Tree := .node [24,113184,430348,902208,3227782,5521457,8532035,13501080,13513435,15731968] R11abaaaa R11abaaab
noncomputable def R11abaaa_q : Bool := refOK cpF 11 [24,113184,430348,902208,3227782,5521457,8532035,13501080,13513435,15731968]
#ktime R11abaaa_q
def R11abaaba : Tree := (.node [24,113184,430348,902208,3227782,5521465,8532035,13501056,15731992] (.node [24,113184,430348,902208,3227782,5521465,8532035,11759815,13501056,15731968] (.node [24,113184,430348,902208,3227782,5521465,8532035,9434179,13501056,15731968] (.node [24,113184,430348,902208,3227782,5521465,7684287,8532035,13501056,15731968] .nil .nil) (.node [24,113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968] .nil .nil)) (.node [24,113184,430348,902208,3227782,5521465,8532035,13501056,15731968] (.node [24,113184,430348,902208,3227782,5521465,8532035,13501056,13616832,15731968] .nil .nil) (.node [24,113184,430348,902208,3227782,5521465,8532035,13501056,15731968,16633152] .nil .nil))) (.node [24,113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968] (.node [24,113184,430348,902208,3227782,5521465,8532059,13501056,15731968] (.node [24,113184,430348,902208,3227782,5521465,8532035,13501080,15731968] .nil .nil) (.node [24,113184,430348,902208,3227782,5521521,5689661,8532035,13501056,15731968] .nil .nil)) (.node [24,113184,430348,902208,3227782,5634609,8532035,13501056,14566065,15731968] (.node [24,113184,430348,902208,3227782,5521521,8532035,13501056,15731968] .nil .nil) (.node [24,113184,430348,902208,3227782,5634609,8532035,13501056,15731968,16010545] .nil .nil))))
noncomputable def R11abaaba_q : Bool := tall (refOK cpF 11) R11abaaba
#ktime R11abaaba_q
def R11abaabb : Tree := (.node [24,113184,430364,902208,3227782,5521465,8532035,13501056,15731968] (.node [24,113184,430348,902208,3227806,5521457,8532035,13501056,15731992] (.node [24,113184,430348,902208,3227782,6145137,8532035,13501056,15731968,16010545] (.node [24,113184,430348,902208,3227782,5689661,8532035,13501056,15875395,16010545] .nil .nil) (.node [24,113184,430348,902208,3227782,7684279,8532035,13501056,15731968,16010545] .nil .nil)) (.node [24,113184,430348,902208,3227806,5521457,8532059,13501056,15731968] (.node [24,113184,430348,902208,3227806,5521457,8532035,13501080,15731968] .nil .nil) (.node [24,113184,430348,902232,3227782,5521457,8532035,13501080,15731968] .nil .nil))) (.node [33,113184,902208,3227782,5689661,8532035,11083800,11514140,13501056,15731968] (.node [24,113184,506668,902208,3227782,5689661,8532035,13501056,15731968,16010545] (.node [24,113184,506668,902208,3227782,5689661,7684279,8532035,13501056,15731968] .nil .nil) (.node [33,113184,506668,902208,3227782,5689661,8532035,11083800,13501056,15731968] .nil .nil)) (.node [64,1088,113184,430348,3227782,5521457,8532035,11083800,13501056,15731968] (.node [64,640,113184,430348,902208,3227782,5521457,8532035,11083800,15731968] .nil .nil) (.node [64,113184,114208,430348,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil))))
noncomputable def R11abaabb_q : Bool := tall (refOK cpF 11) R11abaabb
#ktime R11abaabb_q
def R11abaab : Tree := .node [24,113184,430348,902208,3227782,5689661,8532035,13501056,15731968,16076215] R11abaaba R11abaabb
noncomputable def R11abaab_q : Bool := refOK cpF 11 [24,113184,430348,902208,3227782,5689661,8532035,13501056,15731968,16076215]
#ktime R11abaab_q
def R11abaa : Tree := .node [24,113184,430348,902208,3227782,5521465,7684279,8532035,13501056,15731968] R11abaaa R11abaab
noncomputable def R11abaa_q : Bool := refOK cpF 11 [24,113184,430348,902208,3227782,5521465,7684279,8532035,13501056,15731968]
#ktime R11abaa_q
def R11ababa : Tree := (.node [64,113184,430348,902208,3228294,5521457,8532035,11083800,13501056,15731968] (.node [64,113184,430348,902208,3227782,5521457,8532163,11083800,13501056,15731968] (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032] (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976] (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992] .nil .nil)) (.node [64,113184,430348,902208,3227782,5521457,8532051,11083800,13501056,15731968] (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480] .nil .nil) (.node [64,113184,430348,902208,3227782,5521457,8532059,11083800,13501056,15731968] .nil .nil))) (.node [64,113184,430348,902208,3227782,5521969,8532035,11083800,13501056,15731968] (.node [64,113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968] (.node [64,113184,430348,902208,3227782,5521461,8532035,11083800,13501056,15731968] .nil .nil) (.node [64,113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968] .nil .nil)) (.node [64,113184,430348,902208,3227806,5521457,8532035,11083800,13501056,15731968] (.node [64,113184,430348,902208,3227790,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [64,113184,430348,902208,3227846,5521457,8532035,11083800,13501056,15731968] .nil .nil)))) (.node [64,113312,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [64,113184,431372,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [64,113184,430364,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [64,113184,430348,1048428,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [64,113184,430476,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [64,113200,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [64,113184,431372,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [64,113208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [65,113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968] (.node [64,114208,430348,3227782,5521457,8532035,11083800,13501056,15731968] (.node [64,114208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [65,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [66,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [65,113184,430348,1037644,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [66,113184,430348,902208,3227846,5521457,8532035,11083800,13501056,15731968] .nil .nil)))))
noncomputable def R11ababa_q : Bool := tall (refOK cpF 11) R11ababa
#ktime R11ababa_q
def R11ababb : Tree := (.node [640,113184,430348,902208,902848,3227782,5521457,8532035,11083800,15731968] (.node [640,113184,135168,430348,902208,3227782,5521457,8532035,11083800,15731968] (.node [640,65536,113184,430348,902208,3227782,5521457,8532035,11083800,15731968] (.node [640,36864,113184,430348,902208,3227782,5521457,8532035,11083800,15731968] (.node [640,12288,113184,430348,902208,3227782,5521457,8532035,11083800,15731968] .nil .nil) (.node [640,36896,113184,430348,902208,3227782,5521457,8532035,11083800,15731968] .nil .nil)) (.node [640,81920,113184,430348,902208,3227782,5521457,8532035,11083800,15731968] (.node [640,73728,113184,430348,902208,3227782,5521457,8532035,11083800,15731968] .nil .nil) (.node [640,113184,113312,430348,902208,3227782,5521457,8532035,11083800,15731968] .nil .nil))) (.node [640,113184,311296,430348,902208,3227782,5521457,8532035,11083800,15731968] (.node [640,113184,262144,430348,902208,3227782,5521457,8532035,11083800,15731968] (.node [640,113184,135169,430348,902208,3227782,5521457,8532035,11083800,15731968] .nil .nil) (.node [640,113184,278528,430348,902208,3227782,5521457,8532035,11083800,15731968] .nil .nil)) (.node [640,113184,430348,506668,902208,3227782,5521457,8532035,11083800,15731968] (.node [640,113184,430348,430988,902208,3227782,5521457,8532035,11083800,15731968] .nil .nil) (.node [640,113184,430348,589824,902208,3227782,5521457,8532035,11083800,15731968] .nil .nil)))) (.node [640,113184,430348,902208,3227782,5521457,6280573,8532035,11083800,15731968] (.node [640,113184,430348,902208,3227782,3275430,5521457,8532035,11083800,15731968] (.node [640,113184,430348,902208,1037644,3227782,5521457,8532035,11083800,15731968] (.node [640,113184,430348,902208,917088,3227782,5521457,8532035,11083800,15731968] .nil .nil) (.node [640,113184,430348,902208,1101860,3227782,5521457,8532035,11083800,15731968] .nil .nil)) (.node [640,113184,430348,902208,3227782,4587520,5521457,8532035,11083800,15731968] (.node [640,113184,430348,902208,3227782,3658126,5521457,8532035,11083800,15731968] .nil .nil) (.node [640,113184,430348,902208,3227782,5521457,5765949,8532035,11083800,15731968] .nil .nil))) (.node [640,113184,430348,902208,3227782,5521457,8532035,8532675,11083800,15731968] (.node [640,113184,430348,902208,3227782,5521457,8388608,8532035,11083800,15731968] (.node [640,113184,430348,902208,3227782,5521457,7863231,8532035,11083800,15731968] .nil .nil) (.node [640,113184,430348,902208,3227782,5521457,8396800,8532035,11083800,15731968] .nil .nil)) (.node [640,113184,430348,902208,3227782,5521457,8532035,9434179,11083800,15731968] (.node [640,113184,430348,902208,3227782,5521457,8532035,8632931,11083800,15731968] .nil .nil) (.node [640,113184,430348,902208,3227782,5521457,8532035,11083800,11084440,15731968] .nil .nil)))))
noncomputable def R11ababb_q : Bool := tall (refOK cpF 11) R11ababb
#ktime R11ababb_q
def R11abab : Tree := .node [66,113184,430348,917088,3227782,5521457,8532035,11083800,13501056,15731968] R11ababa R11ababb
noncomputable def R11abab_q : Bool := refOK cpF 11 [66,113184,430348,917088,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime R11abab_q
def R11aba : Tree := .node [64,113184,430348,431372,3227782,5521457,8532035,11083800,13501056,15731968] R11abaa R11abab
noncomputable def R11aba_q : Bool := refOK cpF 11 [64,113184,430348,431372,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime R11aba_q
def R11abbaaa : Tree := (.node [640,113184,430348,902208,3227782,5521457,8532035,11083800,15732608] (.node [640,113184,430348,902208,3227782,5521457,8532035,11083800,14053491,15731968] (.node [640,113184,430348,902208,3227782,5521457,8532035,11083800,11514140,15731968] (.node [640,113184,430348,902208,3227782,5521457,8532035,11083800,11396184,15731968] (.node [640,113184,430348,902208,3227782,5521457,8532035,11083800,11219035,15731968] .nil .nil) .nil) (.node [640,113184,430348,902208,3227782,5521457,8532035,11083800,11759815,15731968] .nil .nil)) (.node [640,113184,430348,902208,3227782,5521457,8532035,11083800,14603197,15731968] (.node [640,113184,430348,902208,3227782,5521457,8532035,11083800,14086527,15731968] .nil .nil) (.node [640,113184,430348,902208,3227782,5521457,8532035,11083800,15731968,16773437] .nil .nil))) (.node [640,113184,430348,902208,3227782,5689661,8532035,11083800,15731968,16605241] (.node [640,113184,430348,902208,3227782,5522097,8532035,11083800,15731968] (.node [640,113184,430348,902208,3227782,5521457,8532035,11084440,15731968] .nil .nil) (.node [640,113184,430348,902208,3227782,5689661,7684279,8532035,11083800,15731968] .nil .nil)) (.node [640,113184,430348,902208,3228294,5521457,8532035,11083800,15731968] (.node [640,113184,430348,902208,3228294,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [640,113184,430348,902208,3275430,5689661,7684279,8532035,11083800,15731968] .nil .nil))))
noncomputable def R11abbaaa_q : Bool := tall (refOK cpF 11) R11abbaaa
#ktime R11abbaaa_q
def R11abbaab : Tree := (.node [12288,113184,430348,902208,3227782,5521457,8532163,11083800,13501056,15731968] (.node [12288,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032] (.node [12288,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976] (.node [12288,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [12288,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992] .nil .nil)) (.node [12288,113184,430348,902208,3227782,5521457,8532051,11083800,13501056,15731968] (.node [12288,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480] .nil .nil) (.node [12288,113184,430348,902208,3227782,5521457,8532059,11083800,13501056,15731968] .nil .nil))) (.node [12288,113184,430364,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [12288,113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968] (.node [12288,113184,430348,902208,3227782,5521457,8533059,11083800,13501056,15731968] .nil .nil) (.node [12288,113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968] .nil .nil)) (.node [36864,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [12288,113184,430476,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [36864,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976] .nil .nil))))
noncomputable def R11abbaab_q : Bool := tall (refOK cpF 11) R11abbaab
#ktime R11abbaab_q
def R11abbaa : Tree := .node [640,113184,430348,902848,3227782,5521457,8532035,11083800,15731968] R11abbaaa R11abbaab
noncomputable def R11abbaa_q : Bool := refOK cpF 11 [640,113184,430348,902848,3227782,5521457,8532035,11083800,15731968]
#ktime R11abbaa_q
def R11abbab : Tree := (.node [36864,113184,431372,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [36864,113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968] (.node [36864,113184,430348,902208,3227782,5521457,8532059,11083800,13501056,15731968] (.node [36864,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480] (.node [36864,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032] .nil .nil) (.node [36864,113184,430348,902208,3227782,5521457,8532051,11083800,13501056,15731968] .nil .nil)) (.node [36864,113184,430348,902208,3227782,5521457,8533059,11083800,13501056,15731968] (.node [36864,113184,430348,902208,3227782,5521457,8532163,11083800,13501056,15731968] .nil .nil) (.node [36864,113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968] .nil .nil))) (.node [36864,113184,430348,902208,3227846,5521457,8532035,11083800,13501056,15731968] (.node [36864,113184,430348,902208,3227790,5521457,8532035,11083800,13501056,15731968] (.node [36864,113184,430348,902208,3227782,5521969,8532035,11083800,13501056,15731968] .nil .nil) (.node [36864,113184,430348,902208,3227806,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [36864,113184,430364,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [36864,113184,430348,902208,3228294,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [36864,113184,430476,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)))) (.node [36896,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032] (.node [36864,114208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [36864,113208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [36864,113200,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [36864,113312,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [36872,113208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [36872,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [36896,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [36896,113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968] (.node [36896,113184,430348,902208,3227782,5521457,8532163,11083800,13501056,15731968] (.node [36896,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480] .nil .nil) (.node [36896,113184,430348,902208,3227782,5521457,8533059,11083800,13501056,15731968] .nil .nil)) (.node [36896,113184,430348,902208,3227846,5521457,8532035,11083800,13501056,15731968] (.node [36896,113184,430348,902208,3227782,5521969,8532035,11083800,13501056,15731968] .nil .nil) (.node [36896,113184,430348,902208,3228294,5521457,8532035,11083800,13501056,15731968] .nil .nil)))))
noncomputable def R11abbab_q : Bool := tall (refOK cpF 11) R11abbab
#ktime R11abbab_q
def R11abba : Tree := .node [36864,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992] R11abbaa R11abbab
noncomputable def R11abba_q : Bool := refOK cpF 11 [36864,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992]
#ktime R11abba_q
def R11abbba : Tree := (.node [65536,113184,430348,902208,3227846,5521457,8532035,11083800,13501056,15731968] (.node [65536,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992] (.node [45056,113184,430349,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [36896,113312,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [36896,113184,431372,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [36896,114208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [65536,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [45062,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [65536,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976] .nil .nil))) (.node [65536,113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968] (.node [65536,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480] (.node [65536,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032] .nil .nil) (.node [65536,113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968] .nil .nil)) (.node [65536,113184,430348,902208,3227790,5521457,8532035,11083800,13501056,15731968] (.node [65536,113184,430348,902208,3227782,5521969,8532035,11083800,13501056,15731968] .nil .nil) (.node [65536,113184,430348,902208,3227806,5521457,8532035,11083800,13501056,15731968] .nil .nil)))) (.node [73728,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992] (.node [65571,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968] (.node [65542,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [65540,113184,430380,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [65571,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [73728,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [65664,113312,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [73728,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976] .nil .nil))) (.node [73728,113184,430348,902208,3227782,5521457,8532059,11083800,13501056,15731968] (.node [73728,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480] (.node [73728,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032] .nil .nil) (.node [73728,113184,430348,902208,3227782,5521457,8532051,11083800,13501056,15731968] .nil .nil)) (.node [73728,113184,430348,902208,3227782,5521457,8533059,11083800,13501056,15731968] (.node [73728,113184,430348,902208,3227782,5521457,8532163,11083800,13501056,15731968] .nil .nil) (.node [73728,113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968] .nil .nil)))))
noncomputable def R11abbba_q : Bool := tall (refOK cpF 11) R11abbba
#ktime R11abbba_q
def R11abbbb : Tree := (.node [73752,113184,113208,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [73728,113184,431372,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [73728,113184,430348,902208,3227846,5521457,8532035,11083800,13501056,15731968] (.node [73728,113184,430348,902208,3227790,5521457,8532035,11083800,13501056,15731968] (.node [73728,113184,430348,902208,3227782,5521969,8532035,11083800,13501056,15731968] .nil .nil) (.node [73728,113184,430348,902208,3227806,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [73728,113184,430364,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [73728,113184,430348,902208,3228294,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [73728,113184,430476,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [73728,114208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [73728,113208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [73728,113200,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [73728,113312,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [73744,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [73736,113184,430380,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [73744,113200,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)))) (.node [81920,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032] (.node [73752,113208,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [73752,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [73752,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [73752,113208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [81920,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976] (.node [81920,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [81920,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992] .nil .nil))) (.node [81920,113184,430348,902208,3227782,5521457,8532163,11083800,13501056,15731968] (.node [81920,113184,430348,902208,3227782,5521457,8532051,11083800,13501056,15731968] (.node [81920,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480] .nil .nil) (.node [81920,113184,430348,902208,3227782,5521457,8532059,11083800,13501056,15731968] .nil .nil)) (.node [81920,113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968] (.node [81920,113184,430348,902208,3227782,5521457,8533059,11083800,13501056,15731968] .nil .nil) (.node [81920,113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968] .nil .nil)))))
noncomputable def R11abbbb_q : Bool := tall (refOK cpF 11) R11abbbb
#ktime R11abbbb_q
def R11abbb : Tree := .node [73728,113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968] R11abbba R11abbbb
noncomputable def R11abbb_q : Bool := refOK cpF 11 [73728,113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968]
#ktime R11abbb_q
def R11abb : Tree := .node [36896,113184,430476,902208,3227782,5521457,8532035,11083800,13501056,15731968] R11abba R11abbb
noncomputable def R11abb_q : Bool := refOK cpF 11 [36896,113184,430476,902208,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime R11abb_q
def R11ab : Tree := .node [640,113184,430348,902208,3227782,5521457,8532035,11083800,11123256,15731968] R11aba R11abb
noncomputable def R11ab_q : Bool := refOK cpF 11 [640,113184,430348,902208,3227782,5521457,8532035,11083800,11123256,15731968]
#ktime R11ab_q
def R11a : Tree := .node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731992,16010553] R11aa R11ab
noncomputable def R11a_q : Bool := refOK cpF 11 [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731992,16010553]
#ktime R11a_q
def R11baaaa : Tree := (.node [113184,113208,430348,902208,3227782,5521457,8532035,12148894,13501056,15731968] (.node [81920,113208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [81920,113184,430364,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [81920,113184,430348,902208,3227846,5521457,8532035,11083800,13501056,15731968] (.node [81920,113184,430348,902208,3227806,5521457,8532035,11083800,13501056,15731968] (.node [81920,113184,430348,902208,3227790,5521457,8532035,11083800,13501056,15731968] .nil .nil) .nil) (.node [81920,113184,430348,902208,3228294,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [81920,113184,431372,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [81920,113184,430476,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [81920,113200,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [81984,113184,430348,902208,3227846,5521457,8532035,11083800,13501056,15731968] (.node [81920,114208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [81920,113312,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [81984,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,113200,430348,902208,3227782,5521457,8532035,13501056,15731968,16330008] (.node [113184,113200,430348,902208,3227782,5521457,8532035,12148894,13501056,15731968] .nil .nil) (.node [113184,113208,430348,902208,3227782,5521457,5521465,8532035,13501056,15731968] .nil .nil)))) (.node [113184,262144,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976] (.node [113184,113208,430348,902208,3227782,5521457,8532035,13501056,15731968,16605241] (.node [113184,113208,430348,902208,3227782,5521457,8532035,13501056,15671960,15731968] (.node [113184,113208,430348,902208,3227782,5521457,8532035,13501056,13501080,15731968] .nil .nil) (.node [113184,113208,430348,902208,3227782,5521457,8532035,13501056,15731968,16330008] .nil .nil)) (.node [113184,114208,430348,3227782,5521457,6145137,8532035,11083800,13501056,15731968] (.node [113184,114208,430348,3227782,4048070,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,262144,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [113184,262144,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968] (.node [113184,262144,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032] (.node [113184,262144,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992] .nil .nil) (.node [113184,262144,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480] .nil .nil)) (.node [113184,262151,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,262145,430349,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,262152,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968] .nil .nil)))))
noncomputable def R11baaaa_q : Bool := tall (refOK cpF 11) R11baaaa
#ktime R11baaaa_q
def R11baaab : Tree := (.node [113184,278528,430348,902208,3227846,5521457,8532035,11083800,13501056,15731968] (.node [113184,278528,430348,902208,3227782,5521457,8532059,11083800,13501056,15731968] (.node [113184,278528,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992] (.node [113184,278528,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,262177,902208,3227782,5689661,8532035,8895343,11083800,13501056,15731968] .nil .nil) (.node [113184,278528,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976] .nil .nil)) (.node [113184,278528,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480] (.node [113184,278528,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032] .nil .nil) (.node [113184,278528,430348,902208,3227782,5521457,8532051,11083800,13501056,15731968] .nil .nil))) (.node [113184,278528,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968] (.node [113184,278528,430348,902208,3227782,5521457,8533059,11083800,13501056,15731968] (.node [113184,278528,430348,902208,3227782,5521457,8532163,11083800,13501056,15731968] .nil .nil) (.node [113184,278528,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,278528,430348,902208,3227790,5521457,8532035,11083800,13501056,15731968] (.node [113184,278528,430348,902208,3227782,5521969,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,278528,430348,902208,3227806,5521457,8532035,11083800,13501056,15731968] .nil .nil)))) (.node [113184,294912,430348,902208,3227790,5521457,8532035,11083800,13501056,15731968] (.node [113184,278528,431372,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,278528,430364,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,278528,430348,902208,3228294,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,278528,430476,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,278592,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968] (.node [113184,278592,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,279552,430348,902208,3227782,5521713,8532035,11083800,13501056,15731968] .nil .nil))) (.node [113184,311296,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032] (.node [113184,294912,430348,902208,3227846,5521457,8532035,11083800,13501056,15731968] (.node [113184,294912,430348,902208,3227806,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,294912,430348,902208,3228294,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,311296,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968] (.node [113184,311296,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480] .nil .nil) (.node [113184,311296,430348,902208,3227782,5521969,8532035,11083800,13501056,15731968] .nil .nil)))))
noncomputable def R11baaab_q : Bool := tall (refOK cpF 11) R11baaab
#ktime R11baaab_q
def R11baaa : Tree := .node [113184,262177,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] R11baaaa R11baaab
noncomputable def R11baaa_q : Bool := refOK cpF 11 [113184,262177,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime R11baaa_q
def R11baaba : Tree := (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13502080,15731968] (.node [113184,430348,430364,902208,3227782,5521457,8532035,13501056,15731992] (.node [113184,344068,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,327716,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,311296,430348,902208,3228294,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,344064,430348,902208,3227782,5521461,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,345088,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,344096,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,375328,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731976] (.node [113184,430348,430476,902208,3227782,5521457,8532035,11083800,15731968,16650112] (.node [113184,430348,430476,902208,3227782,5521457,8532035,11083800,14566065,15731968] .nil .nil) (.node [113184,430348,495884,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15732480] (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731992] .nil .nil) (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501120,15731968] .nil .nil)))) (.node [113184,430348,506668,902208,3227782,5521969,8532035,11083800,13501056,15731968] (.node [113184,430348,506668,902208,3227782,5521457,8532059,11083800,13501056,15731968] (.node [113184,430348,506668,902208,3227782,5521457,8532035,11084824,13501056,15731968] (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083864,13501056,15731968] .nil .nil) (.node [113184,430348,506668,902208,3227782,5521457,8532051,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,506668,902208,3227782,5521461,8532035,11083800,13501056,15731968] (.node [113184,430348,506668,902208,3227782,5521457,8532163,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,506668,902208,3227782,5521465,8532035,11083800,13501056,15731968] .nil .nil))) (.node [113184,430348,506668,902208,3228294,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,506668,902208,3227790,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,506668,902208,3227782,5522481,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,506668,902208,3227806,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,506684,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,506668,902208,3228806,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,506732,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)))))
noncomputable def R11baaba_q : Bool := tall (refOK cpF 11) R11baaba
#ktime R11baaba_q
def R11baabb : Tree := (.node [113184,430348,786432,902208,3227782,5521457,8532035,11083800,13501056,15731992] (.node [113184,430348,589824,902208,3227790,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,589824,902208,3227782,5521457,8532035,11083800,13501056,15732480] (.node [113184,430348,589824,902208,3227782,5521457,8532035,11083800,13501056,15731992] (.node [113184,430348,589824,902208,3227782,5521457,8532035,11083800,13501056,15731976] .nil .nil) (.node [113184,430348,589824,902208,3227782,5521457,8532035,11083800,13501056,15732032] .nil .nil)) (.node [113184,430348,589824,902208,3227782,5521521,8532035,11083800,13501056,15731968] (.node [113184,430348,589824,902208,3227782,5521465,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,589824,902208,3227782,5521969,8532035,11083800,13501056,15731968] .nil .nil))) (.node [113184,430348,589832,902208,3227782,5521457,8532035,11219035,13501056,15731968] (.node [113184,430348,589824,902208,3227846,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,589824,902208,3227806,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,589824,902208,3228294,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,725064,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,589888,1037644,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,786432,902208,3227782,5521457,8532035,11083800,13501056,15731976] .nil .nil)))) (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,786432,902208,3227782,5521521,8532035,11083800,13501056,15731968] (.node [113184,430348,786432,902208,3227782,5521457,8532035,11083800,13501056,15732480] (.node [113184,430348,786432,902208,3227782,5521457,8532035,11083800,13501056,15732032] .nil .nil) (.node [113184,430348,786432,902208,3227782,5521465,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,799296,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,786496,917088,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,902232,3227782,5521457,8532035,13501056,15731992] .nil .nil))) (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15732480] (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731992] (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731976] .nil .nil) (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15732032] .nil .nil)) (.node [113184,430348,902208,917088,3227782,5521457,8532059,11083800,13501056,15731968] (.node [113184,430348,902208,917088,3227782,5521457,8532051,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,917088,3227782,5521457,8532163,11083800,13501056,15731968] .nil .nil)))))
noncomputable def R11baabb_q : Bool := tall (refOK cpF 11) R11baabb
#ktime R11baabb_q
def R11baab : Tree := .node [113184,430348,506796,902208,3227782,5521457,8532035,11083800,13501056,15731968] R11baaba R11baabb
noncomputable def R11baab_q : Bool := refOK cpF 11 [113184,430348,506796,902208,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime R11baab_q
def R11baa : Tree := .node [113184,311296,430348,902208,3227846,5521457,8532035,11083800,13501056,15731968] R11baaa R11baab
noncomputable def R11baa_q : Bool := refOK cpF 11 [113184,311296,430348,902208,3227846,5521457,8532035,11083800,13501056,15731968]
#ktime R11baa_q
def R11babaa : Tree := (.node [113184,430348,902208,1037644,3227782,5521457,8532163,11083800,13501056,15731968] (.node [113184,430348,902208,917112,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,917088,3227806,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,917088,3227782,5521969,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,917088,3227782,5521521,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,917088,3227782,5521465,8532035,11083800,13501056,15731968] .nil .nil) .nil) (.node [113184,430348,902208,917088,3227790,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,917088,3228294,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,917088,3227846,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,917104,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15732032] (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731976] (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731992] .nil .nil)) (.node [113184,430348,902208,1037644,3227782,5521457,8532051,11083800,13501056,15731968] (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15732480] .nil .nil) (.node [113184,430348,902208,1037644,3227782,5521457,8532059,11083800,13501056,15731968] .nil .nil)))) (.node [113184,430348,902208,1037644,3227846,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,1037644,3227782,5521521,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,1037644,3227782,5521461,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,1037644,3227782,5521457,8533059,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,1037644,3227782,5521465,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,1037644,3227790,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,1037644,3227782,5521969,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,1037644,3227806,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [113184,430348,902208,3160066,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,1037772,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,1037644,3228294,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,1048428,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731992] (.node [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731976] .nil .nil) (.node [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15732032] .nil .nil)))))
noncomputable def R11babaa_q : Bool := tall (refOK cpF 11) R11babaa
#ktime R11babaa_q
def R11babab : Tree := (.node [113184,430348,902208,3227782,3658126,5521457,8532163,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,3275494,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,3275430,5521713,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,3275430,5521465,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501080,15731968] .nil .nil) (.node [113184,430348,902208,3227782,3275430,5521521,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,3275438,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,3275430,5521969,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,3275454,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [113184,430348,902208,3227782,3658126,5521457,8532035,11083800,13501056,15732032] (.node [113184,430348,902208,3227782,3658126,5521457,8532035,11083800,13501056,15731976] (.node [113184,430348,902208,3227782,3658126,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,3658126,5521457,8532035,11083800,13501056,15731992] .nil .nil)) (.node [113184,430348,902208,3227782,3658126,5521457,8532051,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,3658126,5521457,8532035,11083800,13501056,15732480] .nil .nil) (.node [113184,430348,902208,3227782,3658126,5521457,8532059,11083800,13501056,15731968] .nil .nil)))) (.node [113184,430348,902208,3227782,4048070,5521465,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,3658126,5521969,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,3658126,5521465,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,3658126,5521457,8533059,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,3658126,5521521,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,3658190,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,3658142,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,3659150,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731970] (.node [113184,430348,902208,3227782,4048070,5521969,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,4048070,5521521,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,4194286,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15732608] (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15732032] .nil .nil) (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13502144,15731968] .nil .nil)))))
noncomputable def R11babab_q : Bool := tall (refOK cpF 11) R11babab
#ktime R11babab_q
def R11baba : Tree := .node [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15732480] R11babaa R11babab
noncomputable def R11baba_q : Bool := refOK cpF 11 [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15732480]
#ktime R11baba_q
def R11babba : Tree := (.node [113184,430348,902208,3227782,5521457,8462338,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,5765949,8533059,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,5690301,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11084440,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083928,14566065,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,5689725,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,5765949,8532035,11083800,13501056,15732480] (.node [113184,430348,902208,3227782,5521457,5765949,8532035,11083800,13501056,15732032] .nil .nil) (.node [113184,430348,902208,3227782,5521457,5765949,8532163,11083800,13501056,15731968] .nil .nil))) (.node [113184,430348,902208,3227782,5521457,6280573,8532035,11083800,13501056,15732480] (.node [113184,430348,902208,3227782,5521457,5766973,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,5766077,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,6280573,8532035,11083800,13501056,15732032] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,7863231,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,6291325,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8456194,8532035,11083800,13501056,15731968] .nil .nil)))) (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501080,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15732032] (.node [113184,430348,902208,3227782,5521457,8501792,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8462344,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731984] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501064,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15732480] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501072,15731968] .nil .nil))) (.node [113184,430348,902208,3227782,5521457,8532035,9434179,11083800,13501056,15731992] (.node [113184,430348,902208,3227782,5521457,8532035,8633059,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,8632939,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,9434179,11083800,13501056,15731976] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,9434179,11083800,13501056,15732480] (.node [113184,430348,902208,3227782,5521457,8532035,9434179,11083800,13501056,15732032] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,9434195,11083800,13501056,15731968] .nil .nil)))))
noncomputable def R11babba_q : Bool := tall (refOK cpF 11) R11babba
#ktime R11babba_q
def R11babbb : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11396184,13501056,15732032] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11124280,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731976] (.node [113184,430348,902208,3227782,5521457,8532035,9437039,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,9434307,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15732032] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731992] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15732480] .nil .nil))) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11219035,13501056,15732480] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11219035,13501056,15731992] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11219035,13501056,15731976] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11219035,13501056,15732032] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11396184,13501056,15731976] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11254395,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11396184,13501056,15731992] .nil .nil)))) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11531615,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11514140,13501056,15732032] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11514140,13501056,15731976] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11396184,13501056,15732480] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11514140,13501056,15731992] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11514268,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11514140,13501056,15732480] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11516799,13501056,15731968] .nil .nil))) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11759815,13501056,15732032] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11759815,13501056,15731976] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11759815,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11759815,13501056,15731992] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11759823,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11759815,13501056,15732480] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11759839,13501056,15731968] .nil .nil)))))
noncomputable def R11babbb_q : Bool := tall (refOK cpF 11) R11babbb
#ktime R11babbb_q
def R11babb : Tree := .node [113184,430348,902208,3227782,5521457,8532035,9434203,11083800,13501056,15731968] R11babba R11babbb
noncomputable def R11babb_q : Bool := refOK cpF 11 [113184,430348,902208,3227782,5521457,8532035,9434203,11083800,13501056,15731968]
#ktime R11babb_q
def R11bab : Tree := .node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13513411,15732480] R11baba R11babb
noncomputable def R11bab_q : Bool := refOK cpF 11 [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13513411,15732480]
#ktime R11bab_q
def R11ba : Tree := .node [113184,430348,902208,917088,3227782,5521457,8533059,11083800,13501056,15731968] R11baa R11bab
noncomputable def R11ba_q : Bool := refOK cpF 11 [113184,430348,902208,917088,3227782,5521457,8533059,11083800,13501056,15731968]
#ktime R11ba_q
def R11bbaaa : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14053491,15732032] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13613728,15732480] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,12319487,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,12148894,13501056,15732032] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,12148894,13501056,15731992] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,12148894,13501056,15731976] .nil .nil) .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,12148894,13501056,15732480] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13613728,15731992] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13613728,15731976] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13613728,15732032] .nil .nil))) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13616832,15732480] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13616832,15731992] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13616832,15731976] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13616832,15732032] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14053491,15731976] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13631203,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14053491,15731992] .nil .nil)))) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14566065,15732480] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14154623,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14086527,15732032] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14053491,15732480] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14086527,15732480] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14566065,15731992] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14566065,15731976] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14566065,15732032] .nil .nil))) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15671960,15731992] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14603197,15732480] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14603197,15732032] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15671960,15731976] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15671960,15732480] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15671960,15732032] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15990759] .nil .nil)))))
noncomputable def R11bbaaa_q : Bool := tall (refOK cpF 11) R11bbaaa
#ktime R11bbaaa_q
def R11bbaab : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731984,15814022] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976,16162060] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976,15875395] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976,15843104] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16251639] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976,15843112] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976,16010545] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976,15875403] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976,16010553] .nil .nil))) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976,16633160] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976,16605241] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976,16330008] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976,16633152] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976,16650120] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976,16650112] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976,16728710] .nil .nil)))) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992,16162076] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992,15875419] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992,15843128] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992,15843104] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992,15875395] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992,16010553] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992,16010545] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992,16162060] .nil .nil))) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992,16633176] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992,16605241] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992,16330008] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992,16633152] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992,16650136] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992,16650112] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992,16728710] .nil .nil)))))
noncomputable def R11bbaab_q : Bool := tall (refOK cpF 11) R11bbaab
#ktime R11bbaab_q
def R11bbaa : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16249343] R11bbaaa R11bbaab
noncomputable def R11bbaa_q : Bool := refOK cpF 11 [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16249343]
#ktime R11bbaa_q
def R11bbaba : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480,15843104] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032,16605241] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032,16162124] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032,15875395] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032,15843168] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032,16010609] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032,16178557] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032,16178493] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032,16330072] .nil .nil))) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032,16773437] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032,16650176] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032,16633152] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032,16728710] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480,15814022] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732096,16010545] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480,15814534] .nil .nil)))) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480,16330520] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480,16162572] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480,15875907] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480,15875395] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480,16162060] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480,16179005] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480,16178493] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480,16330008] .nil .nil))) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480,16650112] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480,16633152] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480,16605241] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480,16633664] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480,16773437] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480,16728710] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15814022,16170319] .nil .nil)))))
noncomputable def R11bbaba_q : Bool := tall (refOK cpF 11) R11bbaba
#ktime R11bbaba_q
def R11bbabba : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13513411,15843104,16650112] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13513411,15731968,16732038] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501080,15731968,15875395] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15974243,16010545] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13513411,15731968,16666545] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13513411,15732480] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13513411,15731968,16764864] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13513411,15814022,16650112] .nil .nil))) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13538188,15732480] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13538188,15731968,16728759] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13538188,15731968,16666545] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13538188,15731968,16736953] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,11123256,13501056,15731968,16605375] (.node [113184,430348,902208,3227782,5521457,8532035,11123256,13501056,15731968,16346526] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11123256,13501056,15731968,16736926] .nil .nil))))
noncomputable def R11bbabba_q : Bool := tall (refOK cpF 11) R11bbabba
#ktime R11bbabba_q
def R11bbabbb : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11514140,13501056,15731992] (.node [113184,430348,902208,3227782,5521457,8532035,11219035,13501056,15731992] (.node [113184,430348,902208,3227782,5521457,8532035,11123256,13538188,15671960,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,11123256,13501056,15731992] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11219035,13501056,15731976] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,11219035,13501056,16162060,16330008] (.node [113184,430348,902208,3227782,5521457,8532035,11219035,13501056,16010545,16330008] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11396184,13501056,15731992] .nil .nil))) (.node [113184,430348,902208,3227782,5521461,6145137,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8632931,11083800,13501056,15875395,16010545] (.node [113184,430348,902208,3227782,5521457,8632931,11083800,13501056,15814022,15875395] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8827215,11083800,13501056,15875395,16010545] .nil .nil)) (.node [113184,430348,902208,3227782,5521461,7852479,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521461,7731895,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521461,8242423,8532035,11083800,13501056,15731968] .nil .nil))))
noncomputable def R11bbabbb_q : Bool := tall (refOK cpF 11) R11bbabbb
#ktime R11bbabbb_q
def R11bbabb : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11123256,13501056,15731976] R11bbabba R11bbabbb
noncomputable def R11bbabb_q : Bool := refOK cpF 11 [113184,430348,902208,3227782,5521457,8532035,11123256,13501056,15731976]
#ktime R11bbabb_q
def R11bbab : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15875395,16076215] R11bbaba R11bbabb
noncomputable def R11bbab_q : Bool := refOK cpF 11 [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15875395,16076215]
#ktime R11bbab_q
def R11bba : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032,15814086] R11bbaa R11bbab
noncomputable def R11bba_q : Bool := refOK cpF 11 [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032,15814086]
#ktime R11bba_q
def R11bbbaa : Tree := (.node [113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968,16633152] (.node [113184,430348,902208,3227782,5521465,8532035,9434179,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521461,8532035,11083800,13501056,15731968,16728759] (.node [113184,430348,902208,3227782,5521461,8532035,11083800,13501056,15731968,16216311] (.node [113184,430348,902208,3227782,5521461,8532035,11083800,13501056,15731968,16076215] (.node [113184,430348,902208,3227782,5521461,8532035,11083800,13501056,15731968,15814022] .nil .nil) .nil) (.node [113184,430348,902208,3227782,5521461,8532035,11083800,13501056,15731968,16605375] .nil .nil)) (.node [113184,430348,902208,3227782,5521465,6145145,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521465,5634617,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521465,7684287,8532035,11083800,13501056,15731968] .nil .nil))) (.node [113184,430348,902208,3227782,5521465,8532035,11083800,11759815,13501056,15731968] (.node [113184,430348,902208,3227782,5521465,8532035,11083800,11396184,13501056,15731968] (.node [113184,430348,902208,3227782,5521465,8532035,11083800,11123256,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521465,8532035,11083800,11514140,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,5521465,8532035,11083800,13501056,13616832,15731968] (.node [113184,430348,902208,3227782,5521465,8532035,11083800,12148894,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968,16605241] .nil .nil)))) (.node [113184,430348,902208,3227782,5521521,7852479,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521521,5689725,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521521,5634609,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521465,8532035,11123256,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521521,5634673,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,5521521,6145137,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521521,5765949,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521521,6280573,8532035,11083800,13501056,15731968] .nil .nil))) (.node [113184,430348,902208,3227782,5521521,8532035,11083800,11219035,13501056,15731968] (.node [113184,430348,902208,3227782,5521521,8532035,9434179,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521521,8532035,8632931,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521521,8532035,11083800,11123256,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,5521521,8532035,11083800,11514140,13501056,15731968] (.node [113184,430348,902208,3227782,5521521,8532035,11083800,11396184,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521521,8532035,11083800,11759815,13501056,15731968] .nil .nil)))))
noncomputable def R11bbbaa_q : Bool := tall (refOK cpF 11) R11bbbaa
#ktime R11bbbaa_q
def R11bbbab : Tree := (.node [113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968,16605305] (.node [113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15671960,15731968] (.node [113184,430348,902208,3227782,5521521,8532035,11083800,13501056,14086527,15731968] (.node [113184,430348,902208,3227782,5521521,8532035,11083800,13501056,13616832,15731968] (.node [113184,430348,902208,3227782,5521521,8532035,11083800,13501056,13613728,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521521,8532035,11083800,13501056,14053491,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,5521521,8532035,11083800,13501056,14566129,15731968] (.node [113184,430348,902208,3227782,5521521,8532035,11083800,13501056,14566065,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521521,8532035,11083800,13501056,14603197,15731968] .nil .nil))) (.node [113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968,16010609] (.node [113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968,15843104] (.node [113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968,15814022] .nil .nil) (.node [113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968,16010545] .nil .nil)) (.node [113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968,16330008] (.node [113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968,16178493] .nil .nil) (.node [113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968,16605241] .nil .nil)))) (.node [113184,430348,902208,3227782,5521717,5689661,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521585,8532035,11083800,13501056,15731968,16010545] (.node [113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968,16728710] (.node [113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968,16633152] .nil .nil) (.node [113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968,16773437] .nil .nil)) (.node [113184,430348,902208,3227782,5521713,8532035,11083800,13501056,15875395,16010545] (.node [113184,430348,902208,3227782,5521713,8532035,11083800,13501056,15843104,16010545] .nil .nil) (.node [113184,430348,902208,3227782,5521713,8532035,11083800,13501056,16010545,16330008] .nil .nil))) (.node [113184,430348,902208,3227782,5521969,5689661,8532035,11083800,13513411,15731968] (.node [113184,430348,902208,3227782,5521717,8532035,11083800,13501056,15731968,15814022] (.node [113184,430348,902208,3227782,5521717,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521717,8532035,11083800,13501056,15731968,16076215] .nil .nil)) (.node [113184,430348,902208,3227782,5521969,8532035,11083800,13538188,15731968] (.node [113184,430348,902208,3227782,5521969,8532035,11083800,13513411,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5522097,5689661,8532035,11083800,13501056,15731968] .nil .nil)))))
noncomputable def R11bbbab_q : Bool := tall (refOK cpF 11) R11bbbab
#ktime R11bbbab_q
def R11bbba : Tree := .node [113184,430348,902208,3227782,5521521,8532035,11083800,12148894,13501056,15731968] R11bbbaa R11bbbab
noncomputable def R11bbba_q : Bool := refOK cpF 11 [113184,430348,902208,3227782,5521521,8532035,11083800,12148894,13501056,15731968]
#ktime R11bbba_q
def R11bbbba : Tree := (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16608703] (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501120,15731968] (.node [113184,430348,902208,3227782,5634609,8532035,11083800,13538188,14566065,15731968] (.node [113184,430348,902208,3227782,5554229,7684279,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5554225,8532035,11083800,13501056,14566065,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5586993,5689661,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,5689661,6045745,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5634865,8532035,11083800,13501056,15731968,16010545] .nil .nil) (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15732480] .nil .nil))) (.node [113184,430348,902208,3227782,5689661,7684791,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5689661,7684279,8532163,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083864,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5689661,7684279,8533059,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16076215] (.node [113184,430348,902208,3227782,5689661,8462369,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605305] .nil .nil)))) (.node [113184,430348,902208,3227782,5689661,8532035,11254395,13501056,15731968,16605241] (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15732032,16605241] (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15732032,16010545] (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731969,16010545] .nil .nil) (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15732032,16010609] .nil .nil)) (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15974243,16010545] (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15732480,16605241] .nil .nil) (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,16010545,16465243] .nil .nil))) (.node [113184,430348,902208,3227782,5689661,8533059,11083800,13501056,15731968,16010545] (.node [113184,430348,902208,3227782,5689661,8532163,11083800,13501056,15731968,16605241] (.node [113184,430348,902208,3227782,5689661,8532163,11083800,13501056,15731968,16010545] .nil .nil) (.node [113184,430348,902208,3227782,5689661,8532547,11083800,13501056,15731968,16010545] .nil .nil)) (.node [113184,430348,902208,3227782,5689661,8827215,11083800,13501056,15875395,16010545] (.node [113184,430348,902208,3227782,5689661,8533059,11083800,13501056,15731968,16605241] .nil .nil) (.node [113184,430348,902208,3227782,5689661,9434179,11083800,13501056,15875395,16010545] .nil .nil)))))
noncomputable def R11bbbba_q : Bool := tall (refOK cpF 11) R11bbbba
#ktime R11bbbba_q
def R11bbbbb : Tree := (.node [113184,430349,902208,3227782,5689661,8532035,11083800,13501056,15731968,16010545] (.node [113184,430348,902208,3228294,5521457,5689661,8532035,11083800,13513411,15731968] (.node [113184,430348,902208,3227782,6145393,8532035,11083800,13501056,15731968,16010545] (.node [113184,430348,902208,3227782,5765949,8532035,11083800,13501056,15875395,16010545] (.node [113184,430348,902208,3227782,5765949,8532035,11083800,13501056,15731968,16010545] .nil .nil) (.node [113184,430348,902208,3227782,6145137,8532035,11083800,13501056,16010545,16330008] .nil .nil)) (.node [113184,430348,902208,3227782,7684279,8532035,11083800,13538188,14566065,15731968] (.node [113184,430348,902208,3227782,6280573,8532035,11083800,13501056,15875395,16010545] .nil .nil) (.node [113184,430348,902208,3227782,7684279,8632931,11083800,13501056,14053491,15731968] .nil .nil))) (.node [113184,430348,902208,4048070,5521457,8532035,11083800,13501056,15814022,16650112] (.node [113184,430348,902208,3228294,5521457,8532035,11083800,13538188,15731968] (.node [113184,430348,902208,3228294,5521457,8532035,11083800,13513411,15731968] .nil .nil) (.node [113184,430348,902208,3275430,5521457,8532035,11083800,13501056,15814022,15875395] .nil .nil)) (.node [113184,430348,917088,3227782,5521457,8532035,11083800,13513411,13616832,15731968] (.node [113184,430348,902208,5521457,7684279,8827215,11083800,11759815,13501056,15731968] .nil .nil) (.node [113184,430349,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] .nil .nil)))) (.node [113184,506668,902208,3227782,5689661,8532035,11083800,13501056,16010545,16330008] (.node [113184,430476,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241] (.node [113184,430476,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] (.node [113184,430412,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430476,902208,3227782,5689661,8532035,11083800,13501056,15731968,16010545] .nil .nil)) (.node [113184,506668,902208,3227782,5689661,8532035,11083800,13501056,15731968,16608569] (.node [113184,506668,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605375] .nil .nil) (.node [113184,506668,902208,3227782,5689661,8532035,11083800,13501056,15843104,16010545] .nil .nil))) (.node [113184,506668,902208,5689661,7684279,8532035,11083800,12148894,13501056,15731968] (.node [113184,506668,902208,3275430,5689661,7684279,8532035,11083800,13501056,15731968] (.node [113184,506668,902208,3227782,7684279,8532035,11083800,13501056,14603197,15731968] .nil .nil) (.node [113184,506668,902208,5689661,7684279,8532035,11083800,11759815,13501056,15731968] .nil .nil)) (.node [113184,902208,3227782,5689661,8532035,11083800,11514140,13501056,15875395,16010545] (.node [113184,902208,3227782,5689661,8532035,8895343,11083800,13501056,15731968,16605241] .nil .nil) (.node [113184,902208,5689661,7684279,8827215,11083800,11759815,13501056,15731968] .nil .nil)))))
noncomputable def R11bbbbb_q : Bool := tall (refOK cpF 11) R11bbbbb
#ktime R11bbbbb_q
def R11bbbb : Tree := .node [113184,430348,902208,3227782,5689725,7684279,8532035,11083800,13501056,15731968] R11bbbba R11bbbbb
noncomputable def R11bbbb_q : Bool := refOK cpF 11 [113184,430348,902208,3227782,5689725,7684279,8532035,11083800,13501056,15731968]
#ktime R11bbbb_q
def R11bbb : Tree := .node [113184,430348,902208,3227782,5554225,7684279,8532035,11083800,13501056,15731968] R11bbba R11bbbb
noncomputable def R11bbb_q : Bool := refOK cpF 11 [113184,430348,902208,3227782,5554225,7684279,8532035,11083800,13501056,15731968]
#ktime R11bbb_q
def R11bb : Tree := .node [113184,430348,902208,3227782,5521461,8532035,8632931,11083800,13501056,15731968] R11bba R11bbb
noncomputable def R11bb_q : Bool := refOK cpF 11 [113184,430348,902208,3227782,5521461,8532035,8632931,11083800,13501056,15731968]
#ktime R11bb_q
def R11b : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11083800,12057583,13501056,15731968] R11ba R11bb
noncomputable def R11b_q : Bool := refOK cpF 11 [113184,430348,902208,3227782,5521457,8532035,11083800,12057583,13501056,15731968]
#ktime R11b_q
def R11 : Tree := .node [81920,113184,430348,902208,3227782,5521969,8532035,11083800,13501056,15731968] R11a R11b
noncomputable def R11_q : Bool := refOK cpF 11 [81920,113184,430348,902208,3227782,5521969,8532035,11083800,13501056,15731968]
#ktime R11_q
def T12aaaaaa : Tree := (.node [8,113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968] .nil .nil)
noncomputable def T12aaaaaa_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12aaaaaa
#ktime T12aaaaaa_q
def T12aaaaab : Tree := .nil
noncomputable def T12aaaaab_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12aaaaab
#ktime T12aaaaab_q
def T12aaaaa : Tree := .node [8,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15814022] T12aaaaaa T12aaaaab
noncomputable def T12aaaaa_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [8,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15814022]
#ktime T12aaaaa_q
def T12aaaaba : Tree := (.node [24,113184,430348,506668,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil)
noncomputable def T12aaaaba_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12aaaaba
#ktime T12aaaaba_q
def T12aaaabb : Tree := .nil
noncomputable def T12aaaabb_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12aaaabb
#ktime T12aaaabb_q
def T12aaaab : Tree := .node [24,113184,430348,902208,917088,3227782,5521457,8532035,13501056,15731968] T12aaaaba T12aaaabb
noncomputable def T12aaaab_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [24,113184,430348,902208,917088,3227782,5521457,8532035,13501056,15731968]
#ktime T12aaaab_q
def T12aaaa : Tree := .node [24,113184,113208,430348,902208,3227782,5521457,8532035,13501056,15731968] T12aaaaa T12aaaab
noncomputable def T12aaaa_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [24,113184,113208,430348,902208,3227782,5521457,8532035,13501056,15731968]
#ktime T12aaaa_q
def T12aaabaa : Tree := (.node [24,113184,430348,902208,3227782,3275430,5521457,5689661,8532035,13501056,15731968] .nil .nil)
noncomputable def T12aaabaa_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12aaabaa
#ktime T12aaabaa_q
def T12aaabab : Tree := .nil
noncomputable def T12aaabab_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12aaabab
#ktime T12aaabab_q
def T12aaaba : Tree := .node [24,113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968] T12aaabaa T12aaabab
noncomputable def T12aaaba_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [24,113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968]
#ktime T12aaaba_q
def T12aaabb : Tree := (.node [24,113184,430348,902208,3227782,5521457,5689661,8532035,8632931,13501056,15731968] .nil .nil)
noncomputable def T12aaabb_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12aaabb
#ktime T12aaabb_q
def T12aaab : Tree := .node [24,113184,430348,902208,3227782,3275430,5521457,8532035,13501056,15731968] T12aaaba T12aaabb
noncomputable def T12aaab_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [24,113184,430348,902208,3227782,3275430,5521457,8532035,13501056,15731968]
#ktime T12aaab_q
def T12aaa : Tree := .node [24,113184,430348,902208,1037644,3227782,5521457,8532035,13501056,15731968] T12aaaa T12aaab
noncomputable def T12aaa_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [24,113184,430348,902208,1037644,3227782,5521457,8532035,13501056,15731968]
#ktime T12aaa_q
def T12aabaa : Tree := (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731992] (.node [24,113184,430348,902208,3227782,5521457,8532035,8632931,13501056,15731968] .nil .nil) .nil)
noncomputable def T12aabaa_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12aabaa
#ktime T12aabaa_q
def T12aabab : Tree := (.node [33,113184,430348,902208,3227782,5689661,8532035,8632931,11083800,13501056,15731968] (.node [24,113184,430348,902208,3227782,5521465,8532035,13501056,15731968] .nil .nil) .nil)
noncomputable def T12aabab_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12aabab
#ktime T12aabab_q
def T12aaba : Tree := .node [24,113184,430348,902208,3227782,5521457,8532035,13501080,15731968] T12aabaa T12aabab
noncomputable def T12aaba_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [24,113184,430348,902208,3227782,5521457,8532035,13501080,15731968]
#ktime T12aaba_q
def T12aabba : Tree := (.node [64,113184,430348,902208,3227782,3275430,5521457,5689661,8532035,11083800,13501056,15731968] (.node [64,113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) .nil)
noncomputable def T12aabba_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12aabba
#ktime T12aabba_q
def T12aabbb : Tree := (.node [64,113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def T12aabbb_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12aabbb
#ktime T12aabbb_q
def T12aabb : Tree := .node [64,113184,430348,902208,3227782,5521457,7684279,8532035,11083800,13501056,15731968] T12aabba T12aabbb
noncomputable def T12aabb_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [64,113184,430348,902208,3227782,5521457,7684279,8532035,11083800,13501056,15731968]
#ktime T12aabb_q
def T12aab : Tree := .node [64,1024,113184,430348,3227782,5521457,5689661,8532035,11083800,13501056,15731968] T12aaba T12aabb
noncomputable def T12aab_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [64,1024,113184,430348,3227782,5521457,5689661,8532035,11083800,13501056,15731968]
#ktime T12aab_q
def T12aa : Tree := .node [24,113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968] T12aaa T12aab
noncomputable def T12aa_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [24,113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968]
#ktime T12aa_q
def T12abaaaa : Tree := (.node [640,113184,430348,902208,3227782,3275430,5521457,5689661,8532035,11083800,15731968] .nil .nil)
noncomputable def T12abaaaa_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12abaaaa
#ktime T12abaaaa_q
def T12abaaab : Tree := .nil
noncomputable def T12abaaab_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12abaaab
#ktime T12abaaab_q
def T12abaaa : Tree := .node [640,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] T12abaaaa T12abaaab
noncomputable def T12abaaa_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [640,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968]
#ktime T12abaaa_q
def T12abaab : Tree := (.node [113184,113200,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [640,113184,430348,902208,3227782,5521457,8532035,11083800,15731968] .nil .nil) .nil)
noncomputable def T12abaab_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12abaab
#ktime T12abaab_q
def T12abaa : Tree := .node [640,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,15731968] T12abaaa T12abaab
noncomputable def T12abaa_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [640,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,15731968]
#ktime T12abaa_q
def T12ababaa : Tree := (.node [113184,113312,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def T12ababaa_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12ababaa
#ktime T12ababaa_q
def T12ababab : Tree := .nil
noncomputable def T12ababab_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12ababab
#ktime T12ababab_q
def T12ababa : Tree := .node [113184,114208,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] T12ababaa T12ababab
noncomputable def T12ababa_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,114208,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968]
#ktime T12ababa_q
def T12ababb : Tree := (.node [113184,430348,430476,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def T12ababb_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12ababb
#ktime T12ababb_q
def T12abab : Tree := .node [113184,114208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] T12ababa T12ababb
noncomputable def T12abab_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,114208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime T12abab_q
def T12aba : Tree := .node [113184,113208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] T12abaa T12abab
noncomputable def T12aba_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,113208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime T12aba_q
def T12abbaaa : Tree := (.node [113184,430348,506668,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def T12abbaaa_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12abbaaa
#ktime T12abbaaa_q
def T12abbaab : Tree := .nil
noncomputable def T12abbaab_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12abbaab
#ktime T12abbaab_q
def T12abbaa : Tree := .node [113184,430348,506668,902208,1048428,3227782,5521457,8532035,11083800,13501056,15731968] T12abbaaa T12abbaab
noncomputable def T12abbaa_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,506668,902208,1048428,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime T12abbaa_q
def T12abbab : Tree := (.node [113184,430348,506668,902208,3227782,5521457,5689661,6145137,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def T12abbab_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12abbab
#ktime T12abbab_q
def T12abba : Tree := .node [113184,430348,506668,902208,3227782,4048070,5521457,8532035,11083800,13501056,15731968] T12abbaa T12abbab
noncomputable def T12abba_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,506668,902208,3227782,4048070,5521457,8532035,11083800,13501056,15731968]
#ktime T12abba_q
def T12abbbaa : Tree := (.node [113184,430348,506668,902208,3227782,5521457,6145137,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def T12abbbaa_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12abbbaa
#ktime T12abbbaa_q
def T12abbbab : Tree := .nil
noncomputable def T12abbbab_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12abbbab
#ktime T12abbbab_q
def T12abbba : Tree := .node [113184,430348,506668,902208,3227782,5521457,7684279,8532035,11083800,13501056,15731968] T12abbbaa T12abbbab
noncomputable def T12abbba_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,506668,902208,3227782,5521457,7684279,8532035,11083800,13501056,15731968]
#ktime T12abbba_q
def T12abbbb : Tree := (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968,15875395] .nil .nil)
noncomputable def T12abbbb_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12abbbb
#ktime T12abbbb_q
def T12abbb : Tree := .node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968,15814022] T12abbba T12abbbb
noncomputable def T12abbb_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968,15814022]
#ktime T12abbb_q
def T12abb : Tree := .node [113184,430348,506668,902208,3227782,5521457,5689661,7684279,8532035,11083800,13501056,15731968] T12abba T12abbb
noncomputable def T12abb_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,506668,902208,3227782,5521457,5689661,7684279,8532035,11083800,13501056,15731968]
#ktime T12abb_q
def T12ab : Tree := .node [113184,430348,506668,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] T12aba T12abb
noncomputable def T12ab_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,506668,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime T12ab_q
def T12a : Tree := .node [64,113184,430348,1037644,3227782,5521457,5689661,8532035,11083800,13501056,15731968] T12aa T12ab
noncomputable def T12a_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [64,113184,430348,1037644,3227782,5521457,5689661,8532035,11083800,13501056,15731968]
#ktime T12a_q
def T12baaaaa : Tree := (.node [113184,430348,506668,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def T12baaaaa_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12baaaaa
#ktime T12baaaaa_q
def T12baaaab : Tree := .nil
noncomputable def T12baaaab_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12baaaab
#ktime T12baaaab_q
def T12baaaa : Tree := .node [113184,430348,902208,917088,3227782,5521457,5689661,8532035,11083800,13501056,13513411,15731968] T12baaaaa T12baaaab
noncomputable def T12baaaa_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,902208,917088,3227782,5521457,5689661,8532035,11083800,13501056,13513411,15731968]
#ktime T12baaaa_q
def T12baaaba : Tree := (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,13513411,15731968] .nil .nil)
noncomputable def T12baaaba_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12baaaba
#ktime T12baaaba_q
def T12baaabb : Tree := .nil
noncomputable def T12baaabb_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12baaabb
#ktime T12baaabb_q
def T12baaab : Tree := .node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,11219035,13501056,15731968] T12baaaba T12baaabb
noncomputable def T12baaab_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,11219035,13501056,15731968]
#ktime T12baaab_q
def T12baaa : Tree := .node [113184,430348,902208,917088,3227782,5521457,5689661,8532035,11083800,13501056,13538188,15731968] T12baaaa T12baaab
noncomputable def T12baaa_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,902208,917088,3227782,5521457,5689661,8532035,11083800,13501056,13538188,15731968]
#ktime T12baaa_q
def T12baabaa : Tree := (.node [113184,430348,902208,3227782,3275430,5521457,5689661,8532035,11083800,13501056,15731968,15875395] .nil .nil)
noncomputable def T12baabaa_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12baabaa
#ktime T12baabaa_q
def T12baabab : Tree := .nil
noncomputable def T12baabab_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12baabab
#ktime T12baabab_q
def T12baaba : Tree := .node [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968,15875395] T12baabaa T12baabab
noncomputable def T12baaba_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968,15875395]
#ktime T12baaba_q
def T12baabb : Tree := (.node [113184,430348,902208,3227782,5521457,5689661,8532035,8632931,11083800,13501056,15731968,15814022] .nil .nil)
noncomputable def T12baabb_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12baabb
#ktime T12baabb_q
def T12baab : Tree := .node [113184,430348,902208,3227782,3275430,5689661,8532035,11083800,13501056,15731968,16010545] T12baaba T12baabb
noncomputable def T12baab_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,902208,3227782,3275430,5689661,8532035,11083800,13501056,15731968,16010545]
#ktime T12baab_q
def T12baa : Tree := .node [113184,430348,902208,1037644,3227782,5689661,7684279,8532035,11083800,13501056,15731968] T12baaa T12baab
noncomputable def T12baa_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,902208,1037644,3227782,5689661,7684279,8532035,11083800,13501056,15731968]
#ktime T12baa_q
def T12babaaa : Tree := (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15732480] .nil .nil)
noncomputable def T12babaaa_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12babaaa
#ktime T12babaaa_q
def T12babaab : Tree := .nil
noncomputable def T12babaab_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12babaab
#ktime T12babaab_q
def T12babaa : Tree := .node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15814022,15875395] T12babaaa T12babaab
noncomputable def T12babaa_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15814022,15875395]
#ktime T12babaa_q
def T12bababa : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,11123256,13501056,15731968] .nil .nil)
noncomputable def T12bababa_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12bababa
#ktime T12bababa_q
def T12bababb : Tree := .nil
noncomputable def T12bababb_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12bababb
#ktime T12bababb_q
def T12babab : Tree := .node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,11254395,13501056,15731968] T12bababa T12bababb
noncomputable def T12babab_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,11254395,13501056,15731968]
#ktime T12babab_q
def T12baba : Tree := .node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13538188,14566065,15731968] T12babaa T12babab
noncomputable def T12baba_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13538188,14566065,15731968]
#ktime T12baba_q
def T12babbaa : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968,15814022] .nil .nil)
noncomputable def T12babbaa_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12babbaa
#ktime T12babbaa_q
def T12babbab : Tree := .nil
noncomputable def T12babbab_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12babbab
#ktime T12babbab_q
def T12babba : Tree := .node [113184,430348,902208,3227782,5521457,8532035,8895343,11083800,13501056,15731968] T12babbaa T12babbab
noncomputable def T12babba_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,902208,3227782,5521457,8532035,8895343,11083800,13501056,15731968]
#ktime T12babba_q
def T12babbb : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992] .nil .nil)
noncomputable def T12babbb_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12babbb
#ktime T12babbb_q
def T12babb : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976] T12babba T12babbb
noncomputable def T12babb_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976]
#ktime T12babb_q
def T12bab : Tree := .node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,12148894,13501056,15731968] T12baba T12babb
noncomputable def T12bab_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,12148894,13501056,15731968]
#ktime T12bab_q
def T12ba : Tree := .node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15732032] T12baa T12bab
noncomputable def T12ba_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15732032]
#ktime T12ba_q
def T12bbaaa : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13513411,15731968,16650112] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480] .nil .nil) .nil)
noncomputable def T12bbaaa_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12bbaaa
#ktime T12bbaaa_q
def T12bbaaba : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11123256,12148894,13501056,15731968] .nil .nil)
noncomputable def T12bbaaba_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12bbaaba
#ktime T12bbaaba_q
def T12bbaabb : Tree := .nil
noncomputable def T12bbaabb_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12bbaabb
#ktime T12bbaabb_q
def T12bbaab : Tree := .node [113184,430348,902208,3227782,5521461,7684279,8532035,11083800,13501056,15731968] T12bbaaba T12bbaabb
noncomputable def T12bbaab_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,902208,3227782,5521461,7684279,8532035,11083800,13501056,15731968]
#ktime T12bbaab_q
def T12bbaa : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11083800,13538188,14566065,15731968] T12bbaaa T12bbaab
noncomputable def T12bbaa_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,902208,3227782,5521457,8532035,11083800,13538188,14566065,15731968]
#ktime T12bbaa_q
def T12bbaba : Tree := (.node [113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521521,5689661,8532035,11083800,13501056,15731968] .nil .nil) .nil)
noncomputable def T12bbaba_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12bbaba
#ktime T12bbaba_q
def T12bbabb : Tree := (.node [113184,430348,902208,3227782,5689661,6145137,8532035,11083800,13501056,14566065,15731968] .nil .nil)
noncomputable def T12bbabb_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12bbabb
#ktime T12bbabb_q
def T12bbab : Tree := .node [113184,430348,902208,3227782,5689661,6145137,7684279,8532035,11083800,13501056,15731968] T12bbaba T12bbabb
noncomputable def T12bbab_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,902208,3227782,5689661,6145137,7684279,8532035,11083800,13501056,15731968]
#ktime T12bbab_q
def T12bba : Tree := .node [113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968] T12bbaa T12bbab
noncomputable def T12bba_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968]
#ktime T12bba_q
def T12bbbaaa : Tree := (.node [113184,430348,902208,3227782,5689661,7684279,8532035,8632931,11083800,13501056,15731968] .nil .nil)
noncomputable def T12bbbaaa_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12bbbaaa
#ktime T12bbbaaa_q
def T12bbbaab : Tree := .nil
noncomputable def T12bbbaab_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12bbbaab
#ktime T12bbbaab_q
def T12bbbaa : Tree := .node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968,15814022] T12bbbaaa T12bbbaab
noncomputable def T12bbbaa_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968,15814022]
#ktime T12bbbaa_q
def T12bbbab : Tree := (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,15814022,16076215] .nil .nil)
noncomputable def T12bbbab_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12bbbab
#ktime T12bbbab_q
def T12bbba : Tree := .node [113184,430348,902208,3227782,5689661,8532035,8632931,11083800,13501056,15731968,16605241] T12bbbaa T12bbbab
noncomputable def T12bbba_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,902208,3227782,5689661,8532035,8632931,11083800,13501056,15731968,16605241]
#ktime T12bbba_q
def T12bbbbaa : Tree := (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16076215] .nil .nil)
noncomputable def T12bbbbaa_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12bbbbaa
#ktime T12bbbbaa_q
def T12bbbbab : Tree := .nil
noncomputable def T12bbbbab_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12bbbbab
#ktime T12bbbbab_q
def T12bbbba : Tree := .node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15875395,16010545] T12bbbbaa T12bbbbab
noncomputable def T12bbbba_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15875395,16010545]
#ktime T12bbbba_q
def T12bbbbb : Tree := (.node [113184,506668,902208,3227782,5689661,8532035,11083800,13501056,15731968,16010545] .nil .nil)
noncomputable def T12bbbbb_q : Bool := tall (expFast false (RP PR T11 R11 11) T11 11) T12bbbbb
#ktime T12bbbbb_q
def T12bbbb : Tree := .node [113184,506668,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] T12bbbba T12bbbbb
noncomputable def T12bbbb_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,506668,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968]
#ktime T12bbbb_q
def T12bbb : Tree := .node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,15814022,16605241] T12bbba T12bbbb
noncomputable def T12bbb_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,15814022,16605241]
#ktime T12bbb_q
def T12bb : Tree := .node [113184,430348,902208,3227782,5689661,7684279,8242423,8532035,11083800,13501056,15731968] T12bba T12bbb
noncomputable def T12bb_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,902208,3227782,5689661,7684279,8242423,8532035,11083800,13501056,15731968]
#ktime T12bb_q
def T12b : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032] T12ba T12bb
noncomputable def T12b_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032]
#ktime T12b_q
def T12 : Tree := .node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968,16010545] T12a T12b
noncomputable def T12_q : Bool := expFast false (RP PR T11 R11 11) T11 11 [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968,16010545]
#ktime T12_q
def R12aaaaa : Tree := (.node [1,113184,430348,902208,3227782,5521457,7684279,8532035,11083800,13501056,15731968] (.node [1,512,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [1,24,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [1,16,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [1,8,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [1,24,113184,430348,902208,3227782,5521457,5689661,8532035,13501056,15731968] .nil .nil)) (.node [1,64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [1,24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil) (.node [1,128,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [1,113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968] (.node [1,113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [1,1024,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [1,113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [1,113184,430348,902208,3227782,4048070,5521457,8532035,11083800,13501056,15731968] (.node [1,113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [1,113184,430348,902208,3227782,5521457,6145137,8532035,11083800,13501056,15731968] .nil .nil)))) (.node [1,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14566065,15731968] (.node [1,113184,430348,902208,3227782,5521457,8532035,11083800,11219035,13501056,15731968] (.node [1,113184,430348,902208,3227782,5521457,8532035,8827215,11083800,13501056,15731968] (.node [1,113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968] .nil .nil) (.node [1,113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968] .nil .nil)) (.node [1,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13513411,15731968] (.node [1,113184,430348,902208,3227782,5521457,8532035,11083800,12148894,13501056,15731968] .nil .nil) (.node [1,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13538188,15731968] .nil .nil))) (.node [1,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16330008] (.node [1,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15875395] (.node [1,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15814022] .nil .nil) (.node [1,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16010545] .nil .nil)) (.node [1,113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] (.node [1,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16650112] .nil .nil) .nil))))
noncomputable def R12aaaaa_q : Bool := tall (refOK cpF 12) R12aaaaa
#ktime R12aaaaa_q
def R12aaaab : Tree := (.node [2,113184,430348,902208,3227782,5521457,6145137,8532035,11083800,13501056,15731968] (.node [2,24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [1,113184,902208,3227782,5521457,5689661,8532035,11083800,11514140,13501056,15731968] (.node [1,113184,506668,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [1,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16010545] .nil .nil) (.node [1,113184,902208,3227782,5521457,5689661,8532035,8827215,11083800,13501056,15731968] .nil .nil)) (.node [2,24,113184,430348,902208,3227782,5521457,5689661,8532035,13501056,15731968] (.node [2,8,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [2,24,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [2,113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] (.node [2,512,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [2,64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [2,113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [2,113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968] (.node [2,113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [2,113184,430348,902208,3227782,4048070,5521457,8532035,11083800,13501056,15731968] .nil .nil)))) (.node [3,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [2,113184,430348,902208,3227782,5521457,8532035,11083800,11219035,13501056,15731968] (.node [2,113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968] (.node [2,113184,430348,902208,3227782,5521457,7684279,8532035,11083800,13501056,15731968] .nil .nil) (.node [2,113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968] .nil .nil)) (.node [2,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16010545] (.node [2,113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] .nil .nil) (.node [2,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241] .nil .nil))) (.node [8,16,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [3,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [3,113184,430348,902208,3227782,5521457,7684279,8532035,11083800,13501056,15731968] .nil .nil) (.node [3,113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] .nil .nil)) (.node [8,24,113184,430348,902208,3227782,5521457,5689661,8532035,13501056,15731968] (.node [8,16,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil) .nil))))
noncomputable def R12aaaab_q : Bool := tall (refOK cpF 12) R12aaaab
#ktime R12aaaab_q
def R12aaaa : Tree := .node [1,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,14566065,15731968] R12aaaaa R12aaaab
noncomputable def R12aaaa_q : Bool := refOK cpF 12 [1,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,14566065,15731968]
#ktime R12aaaa_q
def R12aaaba : Tree := (.node [8,113184,430348,786432,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [8,81920,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [8,12288,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [8,64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [8,24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil) (.node [8,128,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [8,65536,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [8,36864,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [8,73728,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [8,113184,278528,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [8,113184,113192,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [8,98304,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [8,113184,262144,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [8,113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [8,113184,294912,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [8,113184,430348,589824,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)))) (.node [8,113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968] (.node [8,113184,430348,902208,1064960,3227782,5521457,8532035,11083800,13501056,15731968] (.node [8,113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] (.node [8,113184,430348,902208,902216,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [8,113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [8,113184,430348,902208,3145728,3227782,5521457,8532035,11083800,13501056,15731968] (.node [8,113184,430348,902208,2162688,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [8,113184,430348,902208,3227782,3227790,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [8,113184,430348,902208,3227782,5521457,5634609,8532035,11083800,13501056,15731968] (.node [8,113184,430348,902208,3227782,4048070,5521457,8532035,11083800,13501056,15731968] (.node [8,113184,430348,902208,3227782,3658126,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [8,113184,430348,902208,3227782,5521457,5521465,8532035,11083800,13501056,15731968] .nil .nil)) (.node [8,113184,430348,902208,3227782,5521457,7684279,8532035,11083800,13501056,15731968] (.node [8,113184,430348,902208,3227782,5521457,6145137,8532035,11083800,13501056,15731968] .nil .nil) .nil))))
noncomputable def R12aaaba_q : Bool := tall (refOK cpF 12) R12aaaba
#ktime R12aaaba_q
def R12aaabba : Tree := (.node [8,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16605241] (.node [8,113184,430348,902208,3227782,5521457,8532035,11083800,11759815,13501056,15731968] (.node [8,113184,430348,902208,3227782,5521457,8532035,11083800,11396184,13501056,15731968] (.node [8,113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968] .nil .nil) (.node [8,113184,430348,902208,3227782,5521457,8532035,11083800,11514140,13501056,15731968] .nil .nil)) (.node [8,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13616832,15731968] (.node [8,113184,430348,902208,3227782,5521457,8532035,11083800,12148894,13501056,15731968] .nil .nil) (.node [8,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [8,113184,430348,902208,3227782,5521457,8532035,11123256,13501056,15731968] (.node [8,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976] (.node [8,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16633152] .nil .nil) (.node [8,113184,430348,902208,3227782,5521457,8532035,11083800,13501064,15731968] .nil .nil)) (.node [8,113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968] (.node [8,113184,430348,902208,3227782,5521457,8532043,11083800,13501056,15731968] .nil .nil) (.node [8,113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] .nil .nil))))
noncomputable def R12aaabba_q : Bool := tall (refOK cpF 12) R12aaabba
#ktime R12aaabba_q
def R12aaabbb : Tree := (.node [24,12288,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [24,64,113184,430348,902208,3227782,5521457,5689661,8532035,13501056,15731968] (.node [12,113184,430348,902208,3227782,5521457,8532035,11083800,12148894,13501056,15731968] (.node [8,113184,506668,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil) (.node [12,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [24,64,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [24,12288,113184,430348,902208,3227782,5521457,5689661,8532035,13501056,15731968] .nil .nil))) (.node [24,36864,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,36864,113184,430348,902208,3227782,5521457,5689661,8532035,13501056,15731968] (.node [24,12288,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil) (.node [24,36864,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [24,36896,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,36896,113184,430348,902208,3227782,5521457,5689661,8532035,13501056,15731968] .nil .nil) .nil)))
noncomputable def R12aaabbb_q : Bool := tall (refOK cpF 12) R12aaabbb
#ktime R12aaabbb_q
def R12aaabb : Tree := .node [8,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241] R12aaabba R12aaabbb
noncomputable def R12aaabb_q : Bool := refOK cpF 12 [8,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241]
#ktime R12aaabb_q
def R12aaab : Tree := .node [8,113184,430348,902208,3227782,5521457,8532035,9434179,11083800,13501056,15731968] R12aaaba R12aaabb
noncomputable def R12aaab_q : Bool := refOK cpF 12 [8,113184,430348,902208,3227782,5521457,8532035,9434179,11083800,13501056,15731968]
#ktime R12aaab_q
def R12aaa : Tree := .node [8,24,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] R12aaaa R12aaab
noncomputable def R12aaa_q : Bool := refOK cpF 12 [8,24,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime R12aaa_q
def R12aabaaa : Tree := (.node [24,113184,113208,430348,902208,3227782,5521457,5689661,8532035,13501056,15731968] (.node [24,73728,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,65536,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,65536,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [24,73728,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [24,81920,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [24,81920,113184,430348,902208,3227782,5521457,5689661,8532035,13501056,15731968] .nil .nil) (.node [24,81920,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil))) (.node [24,113184,262144,430348,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,113184,262144,430348,902208,3227782,5521457,5689661,8532035,13501056,15731968] (.node [24,113184,113208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [24,113184,262144,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [24,113184,278528,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [24,113184,278528,430348,902208,3227782,5521457,5689661,8532035,13501056,15731968] .nil .nil) (.node [24,113184,278528,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil))))
noncomputable def R12aabaaa_q : Bool := tall (refOK cpF 12) R12aabaaa
#ktime R12aabaaa_q
def R12aabaab : Tree := (.node [24,113184,430348,589824,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,113184,430348,430364,902208,3227782,5521457,8532035,13501056,15731968] (.node [24,113184,430348,430364,902208,3227782,5521457,5689661,8532035,13501056,15731968] (.node [24,113184,311296,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil) (.node [24,113184,430348,430364,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [24,113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [24,113184,430348,506668,902208,3227782,5521457,5689661,8532035,13501056,15731968] .nil .nil) (.node [24,113184,430348,589824,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [24,113184,430348,902208,902232,3227782,5521457,5689661,8532035,13501056,15731968] (.node [24,113184,430348,786432,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [24,113184,430348,786432,902208,3227782,5521457,5689661,8532035,13501056,15731968] .nil .nil) (.node [24,113184,430348,786432,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil)) (.node [24,113184,430348,902208,902232,3227782,5521457,8532035,13501056,15731968] (.node [24,113184,430348,902208,902232,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) .nil)))
noncomputable def R12aabaab_q : Bool := tall (refOK cpF 12) R12aabaab
#ktime R12aabaab_q
def R12aabaa : Tree := .node [24,113184,311296,430348,902208,3227782,5521457,5689661,8532035,13501056,15731968] R12aabaaa R12aabaab
noncomputable def R12aabaa_q : Bool := refOK cpF 12 [24,113184,311296,430348,902208,3227782,5521457,5689661,8532035,13501056,15731968]
#ktime R12aabaa_q
def R12aababa : Tree := (.node [24,113184,430348,902208,3227782,5521457,5689661,6280573,8532035,13501056,15731968] (.node [24,113184,430348,902208,3227782,3658126,5521457,5689661,8532035,13501056,15731968] (.node [24,113184,430348,902208,1037644,3227782,5521457,5689661,8532035,13501056,15731968] (.node [24,113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [24,113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [24,113184,430348,902208,3227782,3658126,5521457,8532035,13501056,15731968] (.node [24,113184,430348,902208,3227782,3658126,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [24,113184,430348,902208,3227782,5521457,5689661,5765949,8532035,13501056,15731968] .nil .nil))) (.node [24,113184,430348,902208,3227782,5521457,5689661,8532035,13501056,15731992] (.node [24,113184,430348,902208,3227782,5521457,5689661,8532035,11759815,13501056,15731968] (.node [24,113184,430348,902208,3227782,5521457,5689661,8532035,9434179,13501056,15731968] .nil .nil) (.node [24,113184,430348,902208,3227782,5521457,5689661,8532035,13501056,13616832,15731968] .nil .nil)) (.node [24,113184,430348,902208,3227782,5521457,5765949,8532035,13501056,15731968] (.node [24,113184,430348,902208,3227782,5521457,5689661,8532035,13501080,15731968] .nil .nil) (.node [24,113184,430348,902208,3227782,5521457,6280573,8532035,13501056,15731968] .nil .nil))))
noncomputable def R12aababa_q : Bool := tall (refOK cpF 12) R12aababa
#ktime R12aababa_q
def R12aababba : Tree := (.node [24,113184,430348,902208,3227782,5521457,8532035,11083800,11514140,13501056,15731968] (.node [24,113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968] (.node [24,113184,430348,902208,3227782,5521457,8532035,9434179,13501056,15731968] .nil .nil) (.node [24,113184,430348,902208,3227782,5521457,8532035,11083800,11396184,13501056,15731968] .nil .nil)) (.node [24,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13616832,15731968] (.node [24,113184,430348,902208,3227782,5521457,8532035,11083800,11759815,13501056,15731968] .nil .nil) (.node [24,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992] .nil .nil)))
noncomputable def R12aababba_q : Bool := tall (refOK cpF 12) R12aababba
#ktime R12aababba_q
def R12aababbb : Tree := (.node [24,113184,430348,902208,3227782,5521457,8532035,11759815,13501056,15731968] (.node [24,113184,430348,902208,3227782,5521457,8532035,11396184,13501056,15731968] (.node [24,113184,430348,902208,3227782,5521457,8532035,11123256,13501056,15731968] .nil .nil) (.node [24,113184,430348,902208,3227782,5521457,8532035,11514140,13501056,15731968] .nil .nil)) (.node [24,113184,430348,902208,3227782,5521465,5689661,8532035,13501056,15731968] (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,13616832,15731968] .nil .nil) .nil))
noncomputable def R12aababbb_q : Bool := tall (refOK cpF 12) R12aababbb
#ktime R12aababbb_q
def R12aababb : Tree := .node [24,113184,430348,902208,3227782,5521457,8532035,11083800,13501080,15731968] R12aababba R12aababbb
noncomputable def R12aababb_q : Bool := refOK cpF 12 [24,113184,430348,902208,3227782,5521457,8532035,11083800,13501080,15731968]
#ktime R12aababb_q
def R12aabab : Tree := .node [24,113184,430348,902208,3227782,5521457,8532035,9434179,11083800,13501056,15731968] R12aababa R12aababb
noncomputable def R12aabab_q : Bool := refOK cpF 12 [24,113184,430348,902208,3227782,5521457,8532035,9434179,11083800,13501056,15731968]
#ktime R12aabab_q
def R12aaba : Tree := .node [24,113184,430348,902208,917088,3227782,5521457,5689661,8532035,13501056,15731968] R12aabaa R12aabab
noncomputable def R12aaba_q : Bool := refOK cpF 12 [24,113184,430348,902208,917088,3227782,5521457,5689661,8532035,13501056,15731968]
#ktime R12aaba_q
def R12aabbaa : Tree := (.node [33,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968] (.node [24,113184,430348,902208,3227782,5689661,8532035,13501056,15731968,16605241] (.node [24,113184,430348,902208,3227782,5689661,7684279,8532035,13501056,15731968] (.node [24,113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] .nil .nil) (.node [24,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241] .nil .nil)) (.node [33,113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968] (.node [33,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil) (.node [33,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [64,1024,113184,430348,3227782,5521457,8532035,11083800,13501056,15731968] (.node [64,512,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [64,128,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [64,1024,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [64,36864,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [64,12288,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [64,36896,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil))))
noncomputable def R12aabbaa_q : Bool := tall (refOK cpF 12) R12aabbaa
#ktime R12aabbaa_q
def R12aabbab : Tree := (.node [64,113184,278528,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [64,113184,113248,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [64,81920,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [64,73728,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [64,98304,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [64,113184,135169,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [64,113184,135168,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [64,113184,262144,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [64,113184,430348,430412,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [64,113184,311296,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [64,113184,294912,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [64,113184,393216,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [64,113184,430348,786432,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [64,113184,430348,589824,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) .nil)))
noncomputable def R12aabbab_q : Bool := tall (refOK cpF 12) R12aabbab
#ktime R12aabbab_q
def R12aabba : Tree := .node [64,65536,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] R12aabbaa R12aabbab
noncomputable def R12aabba_q : Bool := refOK cpF 12 [64,65536,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime R12aabba_q
def R12aabbb : Tree := (.node [64,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15732032] (.node [64,113184,430348,902208,3227782,3658126,5521457,8532035,11083800,13501056,15731968] (.node [64,113184,430348,902208,2162688,3227782,5521457,8532035,11083800,13501056,15731968] (.node [64,113184,430348,902208,1064960,3227782,5521457,8532035,11083800,13501056,15731968] (.node [64,113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [64,113184,430348,902208,1064964,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [64,113184,430348,902208,3227782,3227846,5521457,8532035,11083800,13501056,15731968] (.node [64,113184,430348,902208,3145728,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [64,113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [64,113184,430348,902208,3227782,5242880,5521457,8532035,11083800,13501056,15731968] (.node [64,113184,430348,902208,3227782,4456448,5521457,8532035,11083800,13501056,15731968] (.node [64,113184,430348,902208,3227782,4048070,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [64,113184,430348,902208,3227782,4587520,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [64,113184,430348,902208,3227782,5521457,5521521,8532035,11083800,13501056,15731968] (.node [64,113184,430348,902208,3227782,5243136,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [64,113184,430348,902208,3227782,5521457,5634609,8532035,11083800,13501056,15731968] .nil .nil)))) (.node [64,113184,430348,902208,3227782,5521457,8388608,8532035,11083800,13501056,15731968] (.node [64,113184,430348,902208,3227782,5521457,5765949,8532035,11083800,13501056,15731968] (.node [64,113184,430348,902208,3227782,5521457,5689661,8532035,11083864,13501056,15731968] (.node [64,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501120,15731968] .nil .nil) (.node [64,113184,430348,902208,3227782,5521457,5689725,8532035,11083800,13501056,15731968] .nil .nil)) (.node [64,113184,430348,902208,3227782,5521457,6280573,8532035,11083800,13501056,15731968] (.node [64,113184,430348,902208,3227782,5521457,6145137,8532035,11083800,13501056,15731968] .nil .nil) (.node [64,113184,430348,902208,3227782,5521457,7852479,8532035,11083800,13501056,15731968] .nil .nil))) (.node [64,113184,430348,902208,3227782,5521457,8532035,8827215,11083800,13501056,15731968] (.node [64,113184,430348,902208,3227782,5521457,8519680,8532035,11083800,13501056,15731968] (.node [64,113184,430348,902208,3227782,5521457,8396800,8532035,11083800,13501056,15731968] .nil .nil) (.node [64,113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968] .nil .nil)) (.node [64,113184,430348,902208,3227782,5521457,8532035,9434179,11083800,13501056,15731968] (.node [64,113184,430348,902208,3227782,5521457,8532035,8912896,11083800,13501056,15731968] .nil .nil) .nil))))
noncomputable def R12aabbb_q : Bool := tall (refOK cpF 12) R12aabbb
#ktime R12aabbb_q
def R12aabb : Tree := .node [64,113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] R12aabba R12aabbb
noncomputable def R12aabb_q : Bool := refOK cpF 12 [64,113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime R12aabb_q
def R12aab : Tree := .node [24,113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968] R12aaba R12aabb
noncomputable def R12aab_q : Bool := refOK cpF 12 [24,113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968]
#ktime R12aab_q
def R12aa : Tree := .node [24,65536,113184,430348,902208,3227782,5521457,5689661,8532035,13501056,15731968] R12aaa R12aab
noncomputable def R12aa_q : Bool := refOK cpF 12 [24,65536,113184,430348,902208,3227782,5521457,5689661,8532035,13501056,15731968]
#ktime R12aa_q
def R12abaaa : Tree := (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14566065,15731968] (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,12582912,13501056,15731968] (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,11396184,13501056,15731968] (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968] (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,11083864,13501056,15731968] .nil .nil) (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,11219035,13501056,15731968] .nil .nil)) (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,11759815,13501056,15731968] (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,11514140,13501056,15731968] .nil .nil) (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,12148894,13501056,15731968] .nil .nil))) (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13613728,15731968] (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13513411,15731968] (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13501120,15731968] .nil .nil) (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13538188,15731968] .nil .nil)) (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14053491,15731968] (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13616832,15731968] .nil .nil) (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14086527,15731968] .nil .nil)))) (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16162060] (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15814022] (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15671960,15731968] (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14603197,15731968] .nil .nil) (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15732032] .nil .nil)) (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15875395] (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15843104] .nil .nil) (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16010545] .nil .nil))) (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16633152] (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16330008] (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16178493] .nil .nil) (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16605241] .nil .nil)) (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16728710] (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16650112] .nil .nil) .nil))))
noncomputable def R12abaaa_q : Bool := tall (refOK cpF 12) R12abaaa
#ktime R12abaaa_q
def R12abaabaa : Tree := (.node [64,113184,430348,902208,3227782,5521521,5689661,8532035,11083800,13501056,15731968] (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501120,15731968] (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032] .nil .nil) (.node [64,113184,430348,902208,3227782,5521457,8532035,11083864,13501056,15731968] .nil .nil)) (.node [64,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16010545] (.node [64,113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968] .nil .nil) (.node [64,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241] .nil .nil)))
noncomputable def R12abaabaa_q : Bool := tall (refOK cpF 12) R12abaabaa
#ktime R12abaabaa_q
def R12abaabab : Tree := (.node [64,113184,430348,1037644,3227782,5521457,8532035,11083800,13501056,15731968] (.node [64,113184,430348,917088,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [64,113184,430348,902208,3227846,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [64,113184,430348,917088,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [64,113184,430412,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [64,113184,430412,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil) (.node [64,113184,506668,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil)))
noncomputable def R12abaabab_q : Bool := tall (refOK cpF 12) R12abaabab
#ktime R12abaabab_q
def R12abaaba : Tree := .node [64,113184,430348,902208,3227846,5521457,5689661,8532035,11083800,13501056,15731968] R12abaabaa R12abaabab
noncomputable def R12abaaba_q : Bool := refOK cpF 12 [64,113184,430348,902208,3227846,5521457,5689661,8532035,11083800,13501056,15731968]
#ktime R12abaaba_q
def R12abaabb : Tree := (.node [66,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [65,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [64,113248,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [64,113184,902208,3227782,5521457,5689661,8532035,11083800,11514140,13501056,15731968] .nil .nil) (.node [64,113248,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [65,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [65,113184,430348,902208,3227782,5521457,6145137,8532035,11083800,13501056,15731968] .nil .nil) (.node [66,113184,430348,902208,3227782,4048070,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [640,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [640,113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968] (.node [66,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [640,113184,430348,902208,3227782,3275430,5521457,8532035,11083800,15731968] .nil .nil)) (.node [12288,113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] (.node [12288,113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) .nil)))
noncomputable def R12abaabb_q : Bool := tall (refOK cpF 12) R12abaabb
#ktime R12abaabb_q
def R12abaab : Tree := .node [64,113184,902208,3227782,5521457,5689661,8532035,8827215,11083800,13501056,15731968] R12abaaba R12abaabb
noncomputable def R12abaab_q : Bool := refOK cpF 12 [64,113184,902208,3227782,5521457,5689661,8532035,8827215,11083800,13501056,15731968]
#ktime R12abaab_q
def R12abaa : Tree := .node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16773437] R12abaaa R12abaab
noncomputable def R12abaa_q : Bool := refOK cpF 12 [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16773437]
#ktime R12abaa_q
def R12ababa : Tree := (.node [12352,113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] (.node [12288,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15814022] (.node [12288,113184,430348,902208,3227782,5521457,7684279,8532035,11083800,13501056,15731968] (.node [12288,113184,430348,902208,3227782,4048070,5521457,8532035,11083800,13501056,15731968] (.node [12288,113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [12288,113184,430348,902208,3227782,5521457,6145137,8532035,11083800,13501056,15731968] .nil .nil)) (.node [12288,113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968] (.node [12288,113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968] .nil .nil) (.node [12288,113184,430348,902208,3227782,5521457,8532035,11083800,12148894,13501056,15731968] .nil .nil))) (.node [12288,113184,902208,3227782,5521457,5689661,8532035,11083800,11514140,13501056,15731968] (.node [12288,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241] (.node [12288,113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] .nil .nil) (.node [12288,113184,506668,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil)) (.node [12290,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [12290,113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [12290,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)))) (.node [36864,113184,430348,902208,3227782,5521457,6145137,8532035,11083800,13501056,15731968] (.node [36864,113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] (.node [12352,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [12352,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil) (.node [36864,113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [36864,113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968] (.node [36864,113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [36864,113184,430348,902208,3227782,4048070,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [36864,113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968] (.node [36864,113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968] (.node [36864,113184,430348,902208,3227782,5521457,7684279,8532035,11083800,13501056,15731968] .nil .nil) (.node [36864,113184,430348,902208,3227782,5521457,8532035,8827215,11083800,13501056,15731968] .nil .nil)) (.node [36864,113184,430348,902208,3227782,5521457,8532035,11083800,12148894,13501056,15731968] (.node [36864,113184,430348,902208,3227782,5521457,8532035,11083800,11219035,13501056,15731968] .nil .nil) .nil))))
noncomputable def R12ababa_q : Bool := tall (refOK cpF 12) R12ababa
#ktime R12ababa_q
def R12ababb : Tree := (.node [36872,113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968] (.node [36864,113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] (.node [36864,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15875395] (.node [36864,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14566065,15731968] (.node [36864,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13538188,15731968] .nil .nil) (.node [36864,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15814022] .nil .nil)) (.node [36864,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16330008] (.node [36864,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16010545] .nil .nil) (.node [36864,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16650112] .nil .nil))) (.node [36864,113184,902208,3227782,5521457,5689661,8532035,8827215,11083800,13501056,15731968] (.node [36864,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241] (.node [36864,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16010545] .nil .nil) (.node [36864,113184,506668,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil)) (.node [36868,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [36868,113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [36868,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)))) (.node [36896,113184,430348,902208,3227782,5521457,7684279,8532035,11083800,13501056,15731968] (.node [36896,113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968] (.node [36896,113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [36872,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [36896,113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [36896,113184,430348,902208,3227782,4048070,5521457,8532035,11083800,13501056,15731968] (.node [36896,113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [36896,113184,430348,902208,3227782,5521457,6145137,8532035,11083800,13501056,15731968] .nil .nil))) (.node [36896,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13538188,15731968] (.node [36896,113184,430348,902208,3227782,5521457,8532035,8827215,11083800,13501056,15731968] (.node [36896,113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968] .nil .nil) (.node [36896,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13513411,15731968] .nil .nil)) (.node [36896,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15814022] (.node [36896,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14566065,15731968] .nil .nil) .nil))))
noncomputable def R12ababb_q : Bool := tall (refOK cpF 12) R12ababb
#ktime R12ababb_q
def R12abab : Tree := .node [36864,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13513411,15731968] R12ababa R12ababb
noncomputable def R12abab_q : Bool := refOK cpF 12 [36864,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13513411,15731968]
#ktime R12abab_q
def R12aba : Tree := .node [12288,113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968] R12abaa R12abab
noncomputable def R12aba_q : Bool := refOK cpF 12 [12288,113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime R12aba_q
def R12abbaa : Tree := (.node [65536,113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [36896,113184,902208,3227782,5521457,5689661,8532035,11083800,11514140,13501056,15731968] (.node [36896,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16010545] (.node [36896,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16650112] (.node [36896,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16010545] .nil .nil) (.node [36896,113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] .nil .nil)) (.node [36896,113184,506668,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [36896,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241] .nil .nil) (.node [36896,113184,902208,3227782,5521457,5689661,8532035,8827215,11083800,13501056,15731968] .nil .nil))) (.node [45056,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [37376,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13538188,15731968] (.node [37376,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil) (.node [37376,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [45056,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [45056,113184,430348,902208,3227782,5521457,8532035,8827215,11083800,13501056,15731968] .nil .nil) (.node [45056,113184,902208,3227782,5521457,5689661,8532035,8827215,11083800,13501056,15731968] .nil .nil)))) (.node [65536,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13513411,15731968] (.node [65536,113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968] (.node [65536,113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968] (.node [65536,113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [65536,113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [65536,113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968] (.node [65536,113184,430348,902208,3227782,5521457,8532035,8827215,11083800,13501056,15731968] .nil .nil) (.node [65536,113184,430348,902208,3227782,5521457,8532035,11083800,11219035,13501056,15731968] .nil .nil))) (.node [65536,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16010545] (.node [65536,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15875395] (.node [65536,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13538188,15731968] .nil .nil) (.node [65536,113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] .nil .nil)) (.node [65538,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [65536,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241] .nil .nil) .nil))))
noncomputable def R12abbaa_q : Bool := tall (refOK cpF 12) R12abbaa
#ktime R12abbaa_q
def R12abbaba : Tree := (.node [73728,113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968] (.node [65540,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [65540,113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [65538,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [65540,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil)) (.node [73728,113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [65540,113184,506668,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil) (.node [73728,113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [73728,113184,430348,902208,3227782,5521457,7684279,8532035,11083800,13501056,15731968] (.node [73728,113184,430348,902208,3227782,4048070,5521457,8532035,11083800,13501056,15731968] (.node [73728,113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [73728,113184,430348,902208,3227782,5521457,6145137,8532035,11083800,13501056,15731968] .nil .nil)) (.node [73728,113184,430348,902208,3227782,5521457,8532035,8827215,11083800,13501056,15731968] (.node [73728,113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968] .nil .nil) (.node [73728,113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968] .nil .nil))))
noncomputable def R12abbaba_q : Bool := tall (refOK cpF 12) R12abbaba
#ktime R12abbaba_q
def R12abbabb : Tree := (.node [73728,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16010545] (.node [73728,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14566065,15731968] (.node [73728,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13513411,15731968] (.node [73728,113184,430348,902208,3227782,5521457,8532035,11083800,12148894,13501056,15731968] .nil .nil) (.node [73728,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13538188,15731968] .nil .nil)) (.node [73728,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15814022] (.node [73728,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [73728,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15875395] .nil .nil))) (.node [73728,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16010545] (.node [73728,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16650112] (.node [73728,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16330008] .nil .nil) (.node [73728,113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] .nil .nil)) (.node [73728,113184,506668,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [73728,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241] .nil .nil) .nil)))
noncomputable def R12abbabb_q : Bool := tall (refOK cpF 12) R12abbabb
#ktime R12abbabb_q
def R12abbab : Tree := .node [73728,113184,430348,902208,3227782,5521457,8532035,11083800,11219035,13501056,15731968] R12abbaba R12abbabb
noncomputable def R12abbab_q : Bool := refOK cpF 12 [73728,113184,430348,902208,3227782,5521457,8532035,11083800,11219035,13501056,15731968]
#ktime R12abbab_q
def R12abba : Tree := .node [65538,113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968] R12abbaa R12abbab
noncomputable def R12abba_q : Bool := refOK cpF 12 [65538,113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968]
#ktime R12abba_q
def R12abbbaa : Tree := (.node [75776,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16330008] (.node [73736,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [73736,113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [73728,113184,902208,3227782,5521457,5689661,8532035,11083800,11514140,13501056,15731968] .nil .nil) (.node [73736,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil)) (.node [73760,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241] (.node [73736,113184,506668,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil) (.node [75776,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [81920,113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] (.node [77824,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [77824,113184,430348,902208,3227782,5521457,8532035,11083800,11219035,13501056,15731968] .nil .nil) (.node [81920,113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [81920,113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968] (.node [81920,113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [81920,113184,430348,902208,3227782,4048070,5521457,8532035,11083800,13501056,15731968] .nil .nil))))
noncomputable def R12abbbaa_q : Bool := tall (refOK cpF 12) R12abbbaa
#ktime R12abbbaa_q
def R12abbbab : Tree := (.node [81920,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13513411,15731968] (.node [81920,113184,430348,902208,3227782,5521457,8532035,8827215,11083800,13501056,15731968] (.node [81920,113184,430348,902208,3227782,5521457,7684279,8532035,11083800,13501056,15731968] (.node [81920,113184,430348,902208,3227782,5521457,6145137,8532035,11083800,13501056,15731968] .nil .nil) (.node [81920,113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968] .nil .nil)) (.node [81920,113184,430348,902208,3227782,5521457,8532035,11083800,11219035,13501056,15731968] (.node [81920,113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968] .nil .nil) (.node [81920,113184,430348,902208,3227782,5521457,8532035,11083800,12148894,13501056,15731968] .nil .nil))) (.node [81920,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15814022] (.node [81920,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14566065,15731968] (.node [81920,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13538188,15731968] .nil .nil) (.node [81920,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [81920,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16010545] (.node [81920,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15875395] .nil .nil) .nil)))
noncomputable def R12abbbab_q : Bool := tall (refOK cpF 12) R12abbbab
#ktime R12abbbab_q
def R12abbba : Tree := .node [81920,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] R12abbbaa R12abbbab
noncomputable def R12abbba_q : Bool := refOK cpF 12 [81920,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968]
#ktime R12abbba_q
def R12abbbba : Tree := (.node [81924,113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968] (.node [81920,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241] (.node [81920,113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] (.node [81920,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16650112] .nil .nil) (.node [81920,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16010545] .nil .nil)) (.node [81920,113184,902208,3227782,5521457,5689661,8532035,8827215,11083800,13501056,15731968] (.node [81920,113184,506668,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil) (.node [81920,113184,902208,3227782,5521457,5689661,8532035,11083800,11514140,13501056,15731968] .nil .nil))) (.node [82944,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [81924,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [81924,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil) (.node [82944,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil)) (.node [102400,113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968] (.node [82944,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15814022] .nil .nil) .nil)))
noncomputable def R12abbbba_q : Bool := tall (refOK cpF 12) R12abbbba
#ktime R12abbbba_q
def R12abbbbb : Tree := (.node [113184,114688,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [113184,113248,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [110592,113184,902208,3227782,5521457,5689661,8532035,11083800,11514140,13501056,15731968] (.node [102400,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,113192,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,113312,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,113248,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,114688,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [113184,167936,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,167936,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [113184,114688,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,167936,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968] .nil .nil)) (.node [113184,167969,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968] (.node [113184,167969,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil) .nil)))
noncomputable def R12abbbbb_q : Bool := tall (refOK cpF 12) R12abbbbb
#ktime R12abbbbb_q
def R12abbbb : Tree := .node [102400,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] R12abbbba R12abbbbb
noncomputable def R12abbbb_q : Bool := refOK cpF 12 [102400,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968]
#ktime R12abbbb_q
def R12abbb : Tree := .node [81920,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16330008] R12abbba R12abbbb
noncomputable def R12abbb_q : Bool := refOK cpF 12 [81920,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16330008]
#ktime R12abbb_q
def R12abb : Tree := .node [73728,113184,902208,3227782,5521457,5689661,8532035,8827215,11083800,13501056,15731968] R12abba R12abbb
noncomputable def R12abb_q : Bool := refOK cpF 12 [73728,113184,902208,3227782,5521457,5689661,8532035,8827215,11083800,13501056,15731968]
#ktime R12abb_q
def R12ab : Tree := .node [36896,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15875395] R12aba R12abb
noncomputable def R12ab_q : Bool := refOK cpF 12 [36896,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15875395]
#ktime R12ab_q
def R12a : Tree := .node [64,113184,430348,902208,3227782,5521457,8532035,10485760,11083800,13501056,15731968] R12aa R12ab
noncomputable def R12a_q : Bool := refOK cpF 12 [64,113184,430348,902208,3227782,5521457,8532035,10485760,11083800,13501056,15731968]
#ktime R12a_q
def R12baaaa : Tree := (.node [113184,278528,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968] (.node [113184,262145,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [113184,262144,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968] (.node [113184,262144,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,262144,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,262144,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,262144,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968] (.node [113184,262144,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968] .nil .nil) (.node [113184,262144,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] .nil .nil))) (.node [113184,262152,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241] (.node [113184,262145,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,262145,430348,902208,3227782,5521457,8532035,8827215,11083800,13501056,15731968] .nil .nil) (.node [113184,262145,902208,3227782,5521457,5689661,8532035,8827215,11083800,13501056,15731968] .nil .nil)) (.node [113184,278528,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,278528,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,278528,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)))) (.node [113184,278528,430348,902208,3227782,5521457,8532035,11083800,11219035,13501056,15731968] (.node [113184,278528,430348,902208,3227782,5521457,7684279,8532035,11083800,13501056,15731968] (.node [113184,278528,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [113184,278528,430348,902208,3227782,4048070,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,278528,430348,902208,3227782,5521457,6145137,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,278528,430348,902208,3227782,5521457,8532035,8827215,11083800,13501056,15731968] (.node [113184,278528,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968] .nil .nil) (.node [113184,278528,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968] .nil .nil))) (.node [113184,278528,430348,902208,3227782,5521457,8532035,11083800,13501056,14566065,15731968] (.node [113184,278528,430348,902208,3227782,5521457,8532035,11083800,13501056,13513411,15731968] (.node [113184,278528,430348,902208,3227782,5521457,8532035,11083800,12148894,13501056,15731968] .nil .nil) (.node [113184,278528,430348,902208,3227782,5521457,8532035,11083800,13501056,13538188,15731968] .nil .nil)) (.node [113184,278528,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15814022] (.node [113184,278528,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) .nil))))
noncomputable def R12baaaa_q : Bool := tall (refOK cpF 12) R12baaaa
#ktime R12baaaa_q
def R12baaab : Tree := (.node [113184,299008,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,278528,902208,3227782,5521457,5689661,8532035,11083800,11514140,13501056,15731968] (.node [113184,278528,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] (.node [113184,278528,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16330008] (.node [113184,278528,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16010545] .nil .nil) (.node [113184,278528,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16650112] .nil .nil)) (.node [113184,278528,506668,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [113184,278528,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16010545] .nil .nil) (.node [113184,278528,902208,3227782,5521457,5689661,8532035,8827215,11083800,13501056,15731968] .nil .nil))) (.node [113184,279552,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [113184,278560,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [113184,278560,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,278560,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,279552,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16010545] (.node [113184,279552,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,279552,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16010545] .nil .nil)))) (.node [113184,311296,430348,902208,3227782,5521457,8532035,8827215,11083800,13501056,15731968] (.node [113184,311296,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,299008,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,299008,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,311296,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,311296,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968] (.node [113184,311296,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,311296,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968] .nil .nil))) (.node [113184,311296,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] (.node [113184,311296,430348,902208,3227782,5521457,8532035,11083800,13501056,13538188,15731968] (.node [113184,311296,430348,902208,3227782,5521457,8532035,11083800,13501056,13513411,15731968] .nil .nil) (.node [113184,311296,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15875395] .nil .nil)) (.node [113184,311296,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241] (.node [113184,311296,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16010545] .nil .nil) .nil))))
noncomputable def R12baaab_q : Bool := tall (refOK cpF 12) R12baaab
#ktime R12baaab_q
def R12baaa : Tree := .node [113184,278528,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15875395] R12baaaa R12baaab
noncomputable def R12baaa_q : Bool := refOK cpF 12 [113184,278528,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15875395]
#ktime R12baaa_q
def R12baabaa : Tree := (.node [113184,430348,430349,902208,3227782,5521457,8532035,8827215,11083800,13501056,15731968] (.node [113184,344064,430348,902208,3227782,5521457,7684279,8532035,11083800,13501056,15731968] (.node [113184,315424,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,315424,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,344064,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,344064,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] (.node [113184,344064,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,430349,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil))) (.node [113184,430348,430412,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,430364,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,430349,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,430412,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,446732,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,430476,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,446732,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil))))
noncomputable def R12baabaa_q : Bool := tall (refOK cpF 12) R12baabaa
#ktime R12baabaa_q
def R12baabab : Tree := (.node [113184,430348,506668,902208,3227782,5521457,6280573,8532035,11083800,13501056,15731968] (.node [113184,430348,506668,902208,3227782,3658126,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,506668,786432,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,506668,589824,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,506668,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,506668,902208,3227782,5521457,5634609,8532035,11083800,13501056,15731968] (.node [113184,430348,506668,902208,3227782,3668910,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,506668,902208,3227782,5521457,5765949,8532035,11083800,13501056,15731968] .nil .nil))) (.node [113184,430348,506668,902208,3227782,5521457,8532035,8895343,11083800,13501056,15731968] (.node [113184,430348,506668,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968] (.node [113184,430348,506668,902208,3227782,5521457,7852479,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,506668,902208,3227782,5521457,8532035,8827215,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,506668,902208,3227782,5521457,8532035,9434179,11083800,13501056,15731968] (.node [113184,430348,506668,902208,3227782,5521457,8532035,8912896,11083800,13501056,15731968] .nil .nil) .nil)))
noncomputable def R12baabab_q : Bool := tall (refOK cpF 12) R12baabab
#ktime R12baabab_q
def R12baaba : Tree := .node [113184,430348,446732,902208,3227782,5521457,8532035,11083800,13501056,15731968] R12baabaa R12baabab
noncomputable def R12baaba_q : Bool := refOK cpF 12 [113184,430348,446732,902208,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime R12baaba_q
def R12baabb : Tree := (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15671960,15731968] (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,13538188,15731968] (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,11516732,13501056,15731968] (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,11396184,13501056,15731968] (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,11219035,13501056,15731968] .nil .nil) (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,11514140,13501056,15731968] .nil .nil)) (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,12148894,13501056,15731968] (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,11759815,13501056,15731968] .nil .nil) (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,13513411,15731968] .nil .nil))) (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,14053491,15731968] (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,13613996,15731968] (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,13613728,15731968] .nil .nil) (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,13616832,15731968] .nil .nil)) (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,14566065,15731968] (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,14086527,15731968] .nil .nil) (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,14603197,15731968] .nil .nil)))) (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968,16650112] (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968,16236332] (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968,16162060] (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968,15843104] .nil .nil) (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968,16178493] .nil .nil)) (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968,16605241] (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968,16330008] .nil .nil) (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968,16633152] .nil .nil))) (.node [113184,430348,506668,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241] (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968,16773437] (.node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968,16728710] .nil .nil) (.node [113184,430348,506668,902208,3227782,5689661,8532035,11083800,13501056,15731968,16010545] .nil .nil)) (.node [113184,430348,589824,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,589824,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) .nil))))
noncomputable def R12baabb_q : Bool := tall (refOK cpF 12) R12baabb
#ktime R12baabb_q
def R12baab : Tree := .node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968] R12baaba R12baabb
noncomputable def R12baab_q : Bool := refOK cpF 12 [113184,430348,506668,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968]
#ktime R12baab_q
def R12baa : Tree := .node [113184,315424,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] R12baaa R12baab
noncomputable def R12baa_q : Bool := refOK cpF 12 [113184,315424,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime R12baa_q
def R12babaaa : Tree := (.node [113184,430348,589824,902208,3227782,5689661,8532035,11083800,13501056,15731968,16010545] (.node [113184,430348,589824,902208,3227782,5521457,8532035,11083800,13501056,13513411,15731968] (.node [113184,430348,589824,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968] (.node [113184,430348,589824,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,589824,902208,3227782,5521457,8532035,11083800,11219035,13501056,15731968] .nil .nil)) (.node [113184,430348,589824,902208,3227782,5521457,8532035,11083800,13501056,15731968,15875395] (.node [113184,430348,589824,902208,3227782,5521457,8532035,11083800,13501056,13538188,15731968] .nil .nil) (.node [113184,430348,589824,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] .nil .nil))) (.node [113184,430348,589832,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,589832,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,589824,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241] .nil .nil) (.node [113184,430348,589832,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,589888,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,589888,902208,3227782,5521457,8532035,11083800,11219035,13501056,15731968] .nil .nil) (.node [113184,430348,598016,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil))))
noncomputable def R12babaaa_q : Bool := tall (refOK cpF 12) R12babaaa
#ktime R12babaaa_q
def R12babaab : Tree := (.node [113184,430348,786432,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968] (.node [113184,430348,786432,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,606208,902208,3227782,5521457,8532035,11083800,12148894,13501056,15731968] (.node [113184,430348,598016,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,606208,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,786432,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,786432,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,786432,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968] .nil .nil))) (.node [113184,430348,786496,902208,3227782,5521457,8532035,11083800,13501056,13513411,15731968] (.node [113184,430348,786432,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241] (.node [113184,430348,786432,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,786496,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,802816,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [113184,430348,786496,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) .nil)))
noncomputable def R12babaab_q : Bool := tall (refOK cpF 12) R12babaab
#ktime R12babaab_q
def R12babaa : Tree := .node [113184,430348,598016,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] R12babaaa R12babaab
noncomputable def R12babaa_q : Bool := refOK cpF 12 [113184,430348,598016,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968]
#ktime R12babaa_q
def R12bababa : Tree := (.node [113184,430348,902208,917088,1048428,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,902232,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,868352,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241] (.node [113184,430348,802816,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,902216,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,902336,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,902336,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,917088,1037644,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [113184,430348,902208,917088,3227782,4062950,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,917088,3227782,3658126,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,917088,3227782,3275430,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,917088,3227782,4048070,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,917088,3227782,5521457,5765949,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,917088,3227782,5521457,5634609,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,917088,3227782,5521457,6145137,8532035,11083800,13501056,15731968] .nil .nil))))
noncomputable def R12bababa_q : Bool := tall (refOK cpF 12) R12bababa
#ktime R12bababa_q
def R12bababb : Tree := (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,11219035,13501056,15731968] (.node [113184,430348,902208,917088,3227782,5521457,8532035,8632931,11083800,13501056,15731968] (.node [113184,430348,902208,917088,3227782,5521457,6291325,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,917088,3227782,5521457,6280573,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,917088,3227782,5521457,7852479,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,917088,3227782,5521457,8532035,9436771,11083800,13501056,15731968] (.node [113184,430348,902208,917088,3227782,5521457,8532035,9434179,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,11123256,13501056,15731968] .nil .nil))) (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,11759815,13501056,15731968] (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,11402872,13501056,15731968] (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,11396184,13501056,15731968] .nil .nil) (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,11514140,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,13538188,15731968] (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,12148894,13501056,15731968] .nil .nil) .nil)))
noncomputable def R12bababb_q : Bool := tall (refOK cpF 12) R12bababb
#ktime R12bababb_q
def R12babab : Tree := .node [113184,430348,902208,917088,3227782,5521457,6159985,8532035,11083800,13501056,15731968] R12bababa R12bababb
noncomputable def R12babab_q : Bool := refOK cpF 12 [113184,430348,902208,917088,3227782,5521457,6159985,8532035,11083800,13501056,15731968]
#ktime R12babab_q
def R12baba : Tree := .node [113184,430348,802816,902208,3227782,5521457,8532035,11083800,13501056,14566065,15731968] R12babaa R12babab
noncomputable def R12baba_q : Bool := refOK cpF 12 [113184,430348,802816,902208,3227782,5521457,8532035,11083800,13501056,14566065,15731968]
#ktime R12baba_q
def R12babba : Tree := (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968,16645984] (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968,15814022] (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,14086527,15731968] (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,13631200,15731968] (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,13616832,15731968] .nil .nil) (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,14053491,15731968] .nil .nil)) (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,14603197,15731968] (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,14566065,15731968] .nil .nil) (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15671960,15731968] .nil .nil))) (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968,16178493] (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968,15875395] (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968,15843104] .nil .nil) (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968,16162060] .nil .nil)) (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968,16605241] (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968,16330008] .nil .nil) (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968,16633152] .nil .nil)))) (.node [113184,430348,902208,1037644,3227782,3275430,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,917088,3227782,5689661,7684279,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968,16728710] (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968,16650112] .nil .nil) (.node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968,16773437] .nil .nil)) (.node [113184,430348,902208,917088,3227782,5689661,8532035,11083800,13501056,15731968,16605241] (.node [113184,430348,902208,917088,3227782,5689661,8532035,11083800,13501056,15731968,16010545] .nil .nil) (.node [113184,430348,902208,1037644,1048428,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [113184,430348,902208,1037644,3227782,5521457,5765949,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,1037644,3227782,4183502,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,1037644,3227782,3658126,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,1037644,3227782,5521457,5634609,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,1037644,3227782,5521457,6280573,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,1037644,3227782,5521457,6145137,8532035,11083800,13501056,15731968] .nil .nil) .nil))))
noncomputable def R12babba_q : Bool := tall (refOK cpF 12) R12babba
#ktime R12babba_q
def R12babbb : Tree := (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,14086527,15731968] (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,11759815,13501056,15731968] (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,11123256,13501056,15731968] (.node [113184,430348,902208,1037644,3227782,5521457,8532035,9434179,11083800,13501056,15731968] (.node [113184,430348,902208,1037644,3227782,5521457,8532035,8632931,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,1037644,3227782,5521457,8532035,9434447,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,11514140,13501056,15731968] (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,11396184,13501056,15731968] .nil .nil) (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,11531612,13501056,15731968] .nil .nil))) (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,13616832,15731968] (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,13538188,15731968] (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,12148894,13501056,15731968] .nil .nil) (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,13613728,15731968] .nil .nil)) (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,14053491,15731968] (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,13621196,15731968] .nil .nil) .nil))) (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968,16178493] (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968,15814022] (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,14603197,15731968] (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,14566065,15731968] .nil .nil) (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15671960,15731968] .nil .nil)) (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968,15875395] (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968,15843104] .nil .nil) (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968,16162060] .nil .nil))) (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968,16728710] (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968,16605241] (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968,16330008] .nil .nil) (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968,16633152] .nil .nil)) (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968,16773437] (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968,16768332] .nil .nil) .nil))))
noncomputable def R12babbb_q : Bool := tall (refOK cpF 12) R12babbb
#ktime R12babbb_q
def R12babb : Tree := .node [113184,430348,902208,1037644,3227782,5521457,7852479,8532035,11083800,13501056,15731968] R12babba R12babbb
noncomputable def R12babb_q : Bool := refOK cpF 12 [113184,430348,902208,1037644,3227782,5521457,7852479,8532035,11083800,13501056,15731968]
#ktime R12babb_q
def R12bab : Tree := .node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,13613728,15731968] R12baba R12babb
noncomputable def R12bab_q : Bool := refOK cpF 12 [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,13613728,15731968]
#ktime R12bab_q
def R12ba : Tree := .node [113184,430348,589824,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968] R12baa R12bab
noncomputable def R12ba_q : Bool := refOK cpF 12 [113184,430348,589824,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968]
#ktime R12ba_q
def R12bbaaa : Tree := (.node [113184,430348,902208,3227782,3275430,5521457,8532035,8632931,11083800,13501056,15731968] (.node [113184,430348,902208,2170880,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,1101860,3227782,3275430,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,1048428,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,1037644,3227782,5689661,8532035,11083800,13501056,15731968,16605241] .nil .nil) (.node [113184,430348,902208,1048428,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,1101860,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,1101860,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,2170880,3227782,3275430,5521457,8532035,11083800,13501056,15731968] .nil .nil))) (.node [113184,430348,902208,3227782,3275430,4062950,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,3275430,3658126,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,2170880,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,3275430,3668910,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,3275430,5521457,6280573,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,3275430,5521457,5765949,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,3275430,5521457,7863231,8532035,11083800,13501056,15731968] .nil .nil)))) (.node [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,12188350,13501056,15731968] (.node [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,11396184,13501056,15731968] (.node [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,11123256,13501056,15731968] (.node [113184,430348,902208,3227782,3275430,5521457,8532035,9434179,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,11219035,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,11759815,13501056,15731968] (.node [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,11514140,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,11795175,13501056,15731968] .nil .nil))) (.node [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,14086527,15731968] (.node [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,13616832,15731968] (.node [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,13613728,15731968] .nil .nil) (.node [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,14053491,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15671960,15731968] (.node [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,14603197,15731968] .nil .nil) .nil))))
noncomputable def R12bbaaa_q : Bool := tall (refOK cpF 12) R12bbaaa
#ktime R12bbaaa_q
def R12bbaaba : Tree := (.node [113184,430348,902208,3227782,3658126,5521457,8532035,11083800,13501056,15731968,15814022] (.node [113184,430348,902208,3227782,3658126,5521457,8532035,8632931,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,3275430,5689661,7684279,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968,16775846] .nil .nil) (.node [113184,430348,902208,3227782,3275430,5689661,8532035,11083800,13501056,15731968,16605241] .nil .nil)) (.node [113184,430348,902208,3227782,3658126,5521457,8532035,11083800,11219035,13501056,15731968] (.node [113184,430348,902208,3227782,3658126,5521457,8532035,11083800,11123256,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,3658126,5521457,8532035,11083800,12148894,13501056,15731968] .nil .nil))) (.node [113184,430348,902208,3227782,3658126,5689661,8532035,11083800,13501056,15731968,16605241] (.node [113184,430348,902208,3227782,3658126,5689661,7684279,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,3658126,5521457,8532035,11083800,13501056,15731968,16330008] .nil .nil) (.node [113184,430348,902208,3227782,3658126,5689661,8532035,11083800,13501056,15731968,16010545] .nil .nil)) (.node [113184,430348,902208,3227782,3668910,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,3668910,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,4048070,5689661,7684279,8532035,11083800,13501056,15731968] .nil .nil))))
noncomputable def R12bbaaba_q : Bool := tall (refOK cpF 12) R12bbaaba
#ktime R12bbaaba_q
def R12bbaabb : Tree := (.node [113184,430348,902208,3227782,5521457,5689661,6280573,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,4183502,5521457,5689661,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,4062950,5521457,5689661,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,4048070,5689661,8532035,11083800,13501056,15731968,16605241] .nil .nil) (.node [113184,430348,902208,3227782,4062950,5521457,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,5689661,5689725,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,4183502,5521457,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,5689661,5765949,8532035,11083800,13501056,15731968] .nil .nil))) (.node [113184,430348,902208,3227782,5521457,5689661,8532035,8895343,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,5689661,7863231,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,5689661,6291325,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,5689661,8462336,8532035,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,5689661,8532035,9436771,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,5689661,8532035,9434447,11083800,13501056,15731968] .nil .nil) .nil)))
noncomputable def R12bbaabb_q : Bool := tall (refOK cpF 12) R12bbaabb
#ktime R12bbaabb_q
def R12bbaab : Tree := .node [113184,430348,902208,3227782,4048070,5689661,8532035,11083800,13501056,15731968,16010545] R12bbaaba R12bbaabb
noncomputable def R12bbaab_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,4048070,5689661,8532035,11083800,13501056,15731968,16010545]
#ktime R12bbaab_q
def R12bbaa : Tree := .node [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968,16773437] R12bbaaa R12bbaab
noncomputable def R12bbaa_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968,16773437]
#ktime R12bbaa_q
def R12bbaba : Tree := (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15814022,16162060] (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,12580039,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,11531612,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,11402872,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,11254395,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,11514207,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,12054991,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,11795175,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,12188350,13501056,15731968] .nil .nil))) (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,14154623,15731968] (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,13629123,15731968] (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,13621196,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,14154355,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968,16775846] (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,14677107,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15732096] .nil .nil)))) (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13513411,13616832,15731968] (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15875395,16010545] (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15843104,16010545] (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15814022,16650112] .nil .nil) (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15843104,16650112] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,16010545,16330008] (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15875395,16633152] .nil .nil) (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501120,15731968] .nil .nil))) (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13538188,15671960,15731968] (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13513411,15731968,16650112] (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13513411,14566065,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13513411,15731968,16728710] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083864,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13538188,15731968,16728710] .nil .nil) .nil))))
noncomputable def R12bbaba_q : Bool := tall (refOK cpF 12) R12bbaba
#ktime R12bbaba_q
def R12bbabba : Tree := (.node [113184,430348,902208,3227782,5521457,8462336,8532035,8632931,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,6280573,8532035,8632931,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,5765949,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,5765949,8532035,8632931,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,5765949,8532035,11083800,13501056,15731968,15814022] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,6291325,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,6280573,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,7863231,8532035,11083800,13501056,15731968] .nil .nil))) (.node [113184,430348,902208,3227782,5521457,8532035,8632931,9436771,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,8632931,8895343,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8462336,8532035,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,8632931,9434179,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,11514140,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,11396184,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,11759815,13501056,15731968] .nil .nil))))
noncomputable def R12bbabba_q : Bool := tall (refOK cpF 12) R12bbabba
#ktime R12bbabba_q
def R12bbabbb : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,9434179,11083800,11219035,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968,16605241] (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,14154355,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,13616832,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,14154623,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968,16773437] (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968,16633152] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,9434179,11083800,11123256,13501056,15731968] .nil .nil))) (.node [113184,430348,902208,3227782,5521457,8532035,9436771,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,9434179,11083800,13501056,15731968,16330008] (.node [113184,430348,902208,3227782,5521457,8532035,9434179,11083800,12148894,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,9434447,11083800,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,11219035,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11083864,13501056,15731968] .nil .nil) .nil)))
noncomputable def R12bbabbb_q : Bool := tall (refOK cpF 12) R12bbabbb
#ktime R12bbabbb_q
def R12bbabb : Tree := .node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,11795175,13501056,15731968] R12bbabba R12bbabbb
noncomputable def R12bbabb_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,11795175,13501056,15731968]
#ktime R12bbabb_q
def R12bbab : Tree := .node [113184,430348,902208,3227782,5521457,5689725,8532035,11083800,13501056,15731968] R12bbaba R12bbabb
noncomputable def R12bbab_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5521457,5689725,8532035,11083800,13501056,15731968]
#ktime R12bbab_q
def R12bba : Tree := .node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,11083864,13501056,15731968] R12bbaa R12bbab
noncomputable def R12bba_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,11083864,13501056,15731968]
#ktime R12bba_q
def R12bbbaaa : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,13616832,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,11516732,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,11402872,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,11396184,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,11514140,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,12148894,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,11759815,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,12188350,13501056,15731968] .nil .nil))) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968,16330008] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15710904,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15671960,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968,15843104] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968,16605241] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968,16367416] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968,16644665] .nil .nil))))
noncomputable def R12bbbaaa_q : Bool := tall (refOK cpF 12) R12bbbaaa
#ktime R12bbbaaa_q
def R12bbbaaba : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11531612,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11514207,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11402872,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11531355,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,12054991,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11795175,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,12188350,13501056,15731968] .nil .nil)))
noncomputable def R12bbbaaba_q : Bool := tall (refOK cpF 12) R12bbbaaba
#ktime R12bbbaaba_q
def R12bbbaabb : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13629123,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,12580039,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,12579230,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13621196,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14154623,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14154355,15731968] .nil .nil) .nil))
noncomputable def R12bbbaabb_q : Bool := tall (refOK cpF 12) R12bbbaabb
#ktime R12bbbaabb_q
def R12bbbaab : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11083800,12284127,13501056,15731968] R12bbbaaba R12bbbaabb
noncomputable def R12bbbaab_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5521457,8532035,11083800,12284127,13501056,15731968]
#ktime R12bbbaab_q
def R12bbbaa : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11083800,11254395,13501056,15731968] R12bbbaaa R12bbbaab
noncomputable def R12bbbaa_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5521457,8532035,11083800,11254395,13501056,15731968]
#ktime R12bbbaa_q
def R12bbbabaaaa : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16775846] .nil .nil)
noncomputable def R12bbbabaaaa_q : Bool := tall (refOK cpF 12) R12bbbabaaaa
#ktime R12bbbabaaaa_q
def R12bbbabaaab : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732096] .nil .nil)
noncomputable def R12bbbabaaab_q : Bool := tall (refOK cpF 12) R12bbbabaaab
#ktime R12bbbabaaab_q
def R12bbbabaaa : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731984] R12bbbabaaaa R12bbbabaaab
noncomputable def R12bbbabaaa_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731984]
#ktime R12bbbabaaa_q
def R12bbbabaab : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15814022,16650112] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15814022,16162060] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15843104,16010545] .nil .nil))
noncomputable def R12bbbabaab_q : Bool := tall (refOK cpF 12) R12bbbabaab
#ktime R12bbbabaab_q
def R12bbbabaa : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15814022,15875395] R12bbbabaaa R12bbbabaab
noncomputable def R12bbbabaa_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15814022,15875395]
#ktime R12bbbabaa_q
def R12bbbababa : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15875395,16633152] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15875395,16010545] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,16010545,16330008] .nil .nil))
noncomputable def R12bbbababa_q : Bool := tall (refOK cpF 12) R12bbbababa
#ktime R12bbbababa_q
def R12bbbababba : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501064,15731968] .nil .nil)
noncomputable def R12bbbababba_q : Bool := tall (refOK cpF 12) R12bbbababba
#ktime R12bbbababba_q
def R12bbbababbb : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501120,15731968] .nil .nil)
noncomputable def R12bbbababbb_q : Bool := tall (refOK cpF 12) R12bbbababbb
#ktime R12bbbababbb_q
def R12bbbababb : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11083800,13501080,15731968] R12bbbababba R12bbbababbb
noncomputable def R12bbbababb_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5521457,8532035,11083800,13501080,15731968]
#ktime R12bbbababb_q
def R12bbbabab : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,16162060,16330008] R12bbbababa R12bbbababb
noncomputable def R12bbbabab_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,16162060,16330008]
#ktime R12bbbabab_q
def R12bbbaba : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15843104,16650112] R12bbbabaa R12bbbabab
noncomputable def R12bbbaba_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15843104,16650112]
#ktime R12bbbaba_q
def R12bbbabbaa : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13513411,15731968,16728710] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13513411,14566065,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13538188,15671960,15731968] .nil .nil))
noncomputable def R12bbbabbaa_q : Bool := tall (refOK cpF 12) R12bbbabbaa
#ktime R12bbbabbaa_q
def R12bbbabbaba : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11083864,13501056,15731968] .nil .nil)
noncomputable def R12bbbabbaba_q : Bool := tall (refOK cpF 12) R12bbbabbaba
#ktime R12bbbabbaba_q
def R12bbbabbabb : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11123256,13501056,15731968,16330008] .nil .nil)
noncomputable def R12bbbabbabb_q : Bool := tall (refOK cpF 12) R12bbbabbabb
#ktime R12bbbabbabb_q
def R12bbbabbab : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11123256,13501056,15671960,15731968] R12bbbabbaba R12bbbabbabb
noncomputable def R12bbbabbab_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5521457,8532035,11123256,13501056,15671960,15731968]
#ktime R12bbbabbab_q
def R12bbbabba : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11083800,13538188,15731968,16728710] R12bbbabbaa R12bbbabbab
noncomputable def R12bbbabba_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5521457,8532035,11083800,13538188,15731968,16728710]
#ktime R12bbbabba_q
def R12bbbabbbaa : Tree := (.node [113184,430348,902208,3227782,5521461,5689661,7684279,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def R12bbbabbbaa_q : Bool := tall (refOK cpF 12) R12bbbabbbaa
#ktime R12bbbabbbaa_q
def R12bbbabbbab : Tree := (.node [113184,430348,902208,3227782,5521461,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def R12bbbabbbab_q : Bool := tall (refOK cpF 12) R12bbbabbbab
#ktime R12bbbabbbab_q
def R12bbbabbba : Tree := .node [113184,430348,902208,3227782,5521461,5689661,8532035,11083800,13501056,15731968] R12bbbabbbaa R12bbbabbbab
noncomputable def R12bbbabbba_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5521461,5689661,8532035,11083800,13501056,15731968]
#ktime R12bbbabbba_q
def R12bbbabbbb : Tree := (.node [113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968,16605241] (.node [113184,430348,902208,3227782,5521465,5689661,8532035,11083800,13501056,15731968,16605241] .nil .nil) .nil)
noncomputable def R12bbbabbbb_q : Bool := tall (refOK cpF 12) R12bbbabbbb
#ktime R12bbbabbbb_q
def R12bbbabbb : Tree := .node [113184,430348,902208,3227782,5521465,5689661,8532035,11083800,13501056,15731968] R12bbbabbba R12bbbabbbb
noncomputable def R12bbbabbb_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5521465,5689661,8532035,11083800,13501056,15731968]
#ktime R12bbbabbb_q
def R12bbbabb : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11123256,13501056,15731968,16605241] R12bbbabba R12bbbabbb
noncomputable def R12bbbabb_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5521457,8532035,11123256,13501056,15731968,16605241]
#ktime R12bbbabb_q
def R12bbbab : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11083800,13513411,13616832,15731968] R12bbbaba R12bbbabb
noncomputable def R12bbbab_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5521457,8532035,11083800,13513411,13616832,15731968]
#ktime R12bbbab_q
def R12bbba : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14677107,15731968] R12bbbaa R12bbbab
noncomputable def R12bbba_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14677107,15731968]
#ktime R12bbba_q
def R12bbbbaaaaa : Tree := (.node [113184,430348,902208,3227782,5521585,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def R12bbbbaaaaa_q : Bool := tall (refOK cpF 12) R12bbbbaaaaa
#ktime R12bbbbaaaaa_q
def R12bbbbaaaab : Tree := (.node [113184,430348,902208,3227782,5634609,5689661,8532035,11083800,13501056,14566065,15731968] .nil .nil)
noncomputable def R12bbbbaaaab_q : Bool := tall (refOK cpF 12) R12bbbbaaaab
#ktime R12bbbbaaaab_q
def R12bbbbaaaa : Tree := .node [113184,430348,902208,3227782,5634609,5689661,7684279,8532035,11083800,13501056,15731968] R12bbbbaaaaa R12bbbbaaaab
noncomputable def R12bbbbaaaa_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5634609,5689661,7684279,8532035,11083800,13501056,15731968]
#ktime R12bbbbaaaa_q
def R12bbbbaaab : Tree := (.node [113184,430348,902208,3227782,5634609,8532035,11083800,13501056,15731968,16010545] (.node [113184,430348,902208,3227782,5634609,8532035,11083800,13501056,14566065,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5689661,5765949,7684279,8532035,11083800,13501056,15731968] .nil .nil))
noncomputable def R12bbbbaaab_q : Bool := tall (refOK cpF 12) R12bbbbaaab
#ktime R12bbbbaaab_q
def R12bbbbaaa : Tree := .node [113184,430348,902208,3227782,5634609,5689661,8532035,11083800,13501056,15731968,16010545] R12bbbbaaaa R12bbbbaaab
noncomputable def R12bbbbaaa_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5634609,5689661,8532035,11083800,13501056,15731968,16010545]
#ktime R12bbbbaaa_q
def R12bbbbaab : Tree := (.node [113184,430348,902208,3227782,5689661,6280573,7684279,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5689661,6145137,8532035,11083800,13501056,15731968,16010545] (.node [113184,430348,902208,3227782,5689661,5765949,8532035,11083800,13501056,15731968,16605241] .nil .nil) (.node [113184,430348,902208,3227782,5689661,6145137,8532035,11083800,13501056,15731968,16605241] .nil .nil)) (.node [113184,430348,902208,3227782,5689661,6280573,8532035,11083800,13501056,15731968,16605241] (.node [113184,430348,902208,3227782,5689661,6280573,8532035,11083800,13501056,15731968,16010545] .nil .nil) (.node [113184,430348,902208,3227782,5689661,7684279,7731895,8532035,11083800,13501056,15731968] .nil .nil)))
noncomputable def R12bbbbaab_q : Bool := tall (refOK cpF 12) R12bbbbaab
#ktime R12bbbbaab_q
def R12bbbbaa : Tree := .node [113184,430348,902208,3227782,5689661,5765949,8532035,11083800,13501056,15731968,16010545] R12bbbbaaa R12bbbbaab
noncomputable def R12bbbbaa_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5689661,5765949,8532035,11083800,13501056,15731968,16010545]
#ktime R12bbbbaa_q
def R12bbbbab : Tree := (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,13613728,15731968] (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,11396184,13501056,15731968] (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,11123256,13501056,15731968] (.node [113184,430348,902208,3227782,5689661,7684279,8532035,9434179,11083800,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,11219035,13501056,15731968] .nil .nil)) (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,11759815,13501056,15731968] (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,11514140,13501056,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,12148894,13501056,15731968] .nil .nil))) (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968,16010545] (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15671960,15731968] (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,13616832,15731968] .nil .nil) (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968,15843104] .nil .nil)) (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968,16178493] (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968,16076215] .nil .nil) .nil)))
noncomputable def R12bbbbab_q : Bool := tall (refOK cpF 12) R12bbbbab
#ktime R12bbbbab_q
def R12bbbba : Tree := .node [113184,430348,902208,3227782,5689661,7684279,7852479,8532035,11083800,13501056,15731968] R12bbbbaa R12bbbbab
noncomputable def R12bbbba_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5689661,7684279,7852479,8532035,11083800,13501056,15731968]
#ktime R12bbbba_q
def R12bbbbba : Tree := (.node [113184,430348,902208,3227782,5689661,7852479,8532035,11083800,13501056,15731968,16605241] (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968,16633152] (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968,16605241] (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968,16330008] .nil .nil) (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968,16605375] .nil .nil)) (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968,16728759] (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968,16728710] .nil .nil) (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968,16773437] .nil .nil))) (.node [113184,430348,902208,3227782,5689661,8532035,11083800,11514140,13501056,15731968,16605241] (.node [113184,430348,902208,3227782,5689661,8532035,11083800,11123256,13501056,15731968,16605241] (.node [113184,430348,902208,3227782,5689661,8532035,9434179,11083800,13501056,15731968,16605241] .nil .nil) (.node [113184,430348,902208,3227782,5689661,8532035,11083800,11396184,13501056,15731968,16605241] .nil .nil)) (.node [113184,430348,902208,3227782,5689661,8532035,11083800,12148894,13501056,15731968,16605241] (.node [113184,430348,902208,3227782,5689661,8532035,11083800,11759815,13501056,15731968,16605241] .nil .nil) .nil)))
noncomputable def R12bbbbba_q : Bool := tall (refOK cpF 12) R12bbbbba
#ktime R12bbbbba_q
def R12bbbbbba : Tree := (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241,16644665] (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241,16633152] (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241,16605375] .nil .nil) (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241,16639097] .nil .nil)) (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605375] (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241,16773437] .nil .nil) (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15843104,16010545] .nil .nil)))
noncomputable def R12bbbbbba_q : Bool := tall (refOK cpF 12) R12bbbbbba
#ktime R12bbbbbba_q
def R12bbbbbbb : Tree := (.node [113184,430348,902208,3227782,6280573,8532035,11083800,13501056,15731968,16010545] (.node [113184,430348,902208,3227782,5765949,8532035,11083800,13501056,15731968,16010545] (.node [113184,430348,902208,3227782,5689661,8532035,11123256,13501056,15731968,16605241] .nil .nil) (.node [113184,430348,902208,3227782,6145137,8532035,11083800,13501056,15731968,16010545] .nil .nil)) (.node [113184,902208,3227782,5689661,8532035,11083800,11514140,13501056,15731968,16605241] (.node [113184,506668,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241] .nil .nil) .nil))
noncomputable def R12bbbbbbb_q : Bool := tall (refOK cpF 12) R12bbbbbbb
#ktime R12bbbbbbb_q
def R12bbbbbb : Tree := .node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,16010545,16330008] R12bbbbbba R12bbbbbbb
noncomputable def R12bbbbbb_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,16010545,16330008]
#ktime R12bbbbbb_q
def R12bbbbb : Tree := .node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,13616832,15731968,16605241] R12bbbbba R12bbbbbb
noncomputable def R12bbbbb_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,13616832,15731968,16605241]
#ktime R12bbbbb_q
def R12bbbb : Tree := .node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968,16216311] R12bbbba R12bbbbb
noncomputable def R12bbbb_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968,16216311]
#ktime R12bbbb_q
def R12bbb : Tree := .node [113184,430348,902208,3227782,5521585,5689661,8532035,11083800,13501056,15731968] R12bbba R12bbbb
noncomputable def R12bbb_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5521585,5689661,8532035,11083800,13501056,15731968]
#ktime R12bbb_q
def R12bb : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,11254395,13501056,15731968] R12bba R12bbb
noncomputable def R12bb_q : Bool := refOK cpF 12 [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,11254395,13501056,15731968]
#ktime R12bb_q
def R12b : Tree := .node [113184,430348,902208,1037644,3227782,5689661,8532035,11083800,13501056,15731968,16010545] R12ba R12bb
noncomputable def R12b_q : Bool := refOK cpF 12 [113184,430348,902208,1037644,3227782,5689661,8532035,11083800,13501056,15731968,16010545]
#ktime R12b_q
def R12 : Tree := .node [113184,167969,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] R12a R12b
noncomputable def R12_q : Bool := refOK cpF 12 [113184,167969,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime R12_q
def T13aa : Tree := (.node [24,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [24,113184,430348,902208,3227782,5521457,5689661,8532035,13501056,15731968] (.node [8,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) .nil) (.node [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .nil .nil))
noncomputable def T13aa_q : Bool := tall (expFast false (RP PR T12 R12 12) T12 12) T13aa
#ktime T13aa_q
def T13aba : Tree := (.node [113184,430348,506668,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.node [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil) .nil)
noncomputable def T13aba_q : Bool := tall (expFast false (RP PR T12 R12 12) T12 12) T13aba
#ktime T13aba_q
def T13abb : Tree := (.node [113184,430348,902208,917088,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def T13abb_q : Bool := tall (expFast false (RP PR T12 R12 12) T12 12) T13abb
#ktime T13abb_q
def T13ab : Tree := .node [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968] T13aba T13abb
noncomputable def T13ab_q : Bool := expFast false (RP PR T12 R12 12) T12 12 [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime T13ab_q
def T13a : Tree := .node [64,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] T13aa T13ab
noncomputable def T13a_q : Bool := expFast false (RP PR T12 R12 12) T12 12 [64,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968]
#ktime T13a_q
def T13baa : Tree := (.node [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,1037644,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil) .nil)
noncomputable def T13baa_q : Bool := tall (expFast false (RP PR T12 R12 12) T12 12) T13baa
#ktime T13baa_q
def T13bab : Tree := (.node [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def T13bab_q : Bool := tall (expFast false (RP PR T12 R12 12) T12 12) T13bab
#ktime T13bab_q
def T13ba : Tree := .node [113184,430348,902208,3227782,3275430,5521457,5689661,8532035,11083800,13501056,15731968] T13baa T13bab
noncomputable def T13ba_q : Bool := expFast false (RP PR T12 R12 12) T12 12 [113184,430348,902208,3227782,3275430,5521457,5689661,8532035,11083800,13501056,15731968]
#ktime T13ba_q
def T13bb : Tree := (.node [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968] .nil .nil) .nil) (.node [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241] .nil .nil))
noncomputable def T13bb_q : Bool := tall (expFast false (RP PR T12 R12 12) T12 12) T13bb
#ktime T13bb_q
def T13b : Tree := .node [113184,430348,902208,3227782,5521457,5689661,8532035,8632931,11083800,13501056,15731968] T13ba T13bb
noncomputable def T13b_q : Bool := expFast false (RP PR T12 R12 12) T12 12 [113184,430348,902208,3227782,5521457,5689661,8532035,8632931,11083800,13501056,15731968]
#ktime T13b_q
def T13 : Tree := .node [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] T13a T13b
noncomputable def T13_q : Bool := expFast false (RP PR T12 R12 12) T12 12 [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime T13_q
def R13aaaaa : Tree := (.node [1,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def R13aaaaa_q : Bool := tall (refOK cpF 13) R13aaaaa
#ktime R13aaaaa_q
def R13aaaab : Tree := .nil
noncomputable def R13aaaab_q : Bool := tall (refOK cpF 13) R13aaaab
#ktime R13aaaab_q
def R13aaaa : Tree := .node [1,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] R13aaaaa R13aaaab
noncomputable def R13aaaa_q : Bool := refOK cpF 13 [1,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime R13aaaa_q
def R13aaaba : Tree := (.node [2,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def R13aaaba_q : Bool := tall (refOK cpF 13) R13aaaba
#ktime R13aaaba_q
def R13aaabb : Tree := .nil
noncomputable def R13aaabb_q : Bool := tall (refOK cpF 13) R13aaabb
#ktime R13aaabb_q
def R13aaab : Tree := .node [8,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] R13aaaba R13aaabb
noncomputable def R13aaab_q : Bool := refOK cpF 13 [8,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968]
#ktime R13aaab_q
def R13aaa : Tree := .node [2,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] R13aaaa R13aaab
noncomputable def R13aaa_q : Bool := refOK cpF 13 [2,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968]
#ktime R13aaa_q
def R13aabaa : Tree := (.node [12288,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def R13aabaa_q : Bool := tall (refOK cpF 13) R13aabaa
#ktime R13aabaa_q
def R13aabab : Tree := .nil
noncomputable def R13aabab_q : Bool := tall (refOK cpF 13) R13aabab
#ktime R13aabab_q
def R13aaba : Tree := .node [12288,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] R13aabaa R13aabab
noncomputable def R13aaba_q : Bool := refOK cpF 13 [12288,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime R13aaba_q
def R13aabba : Tree := (.node [36864,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def R13aabba_q : Bool := tall (refOK cpF 13) R13aabba
#ktime R13aabba_q
def R13aabbb : Tree := .nil
noncomputable def R13aabbb_q : Bool := tall (refOK cpF 13) R13aabbb
#ktime R13aabbb_q
def R13aabb : Tree := .node [36896,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] R13aabba R13aabbb
noncomputable def R13aabb_q : Bool := refOK cpF 13 [36896,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968]
#ktime R13aabb_q
def R13aab : Tree := .node [36864,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] R13aaba R13aabb
noncomputable def R13aab_q : Bool := refOK cpF 13 [36864,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968]
#ktime R13aab_q
def R13aa : Tree := .node [24,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] R13aaa R13aab
noncomputable def R13aa_q : Bool := refOK cpF 13 [24,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968]
#ktime R13aa_q
def R13abaaa : Tree := (.node [65536,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def R13abaaa_q : Bool := tall (refOK cpF 13) R13abaaa
#ktime R13abaaa_q
def R13abaab : Tree := .nil
noncomputable def R13abaab_q : Bool := tall (refOK cpF 13) R13abaab
#ktime R13abaab_q
def R13abaa : Tree := .node [65536,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] R13abaaa R13abaab
noncomputable def R13abaa_q : Bool := refOK cpF 13 [65536,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime R13abaa_q
def R13ababa : Tree := (.node [73728,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def R13ababa_q : Bool := tall (refOK cpF 13) R13ababa
#ktime R13ababa_q
def R13ababb : Tree := .nil
noncomputable def R13ababb_q : Bool := tall (refOK cpF 13) R13ababb
#ktime R13ababb_q
def R13abab : Tree := .node [81920,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] R13ababa R13ababb
noncomputable def R13abab_q : Bool := refOK cpF 13 [81920,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968]
#ktime R13abab_q
def R13aba : Tree := .node [73728,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] R13abaa R13abab
noncomputable def R13aba_q : Bool := refOK cpF 13 [73728,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968]
#ktime R13aba_q
def R13abbaa : Tree := (.node [113184,262144,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def R13abbaa_q : Bool := tall (refOK cpF 13) R13abbaa
#ktime R13abbaa_q
def R13abbab : Tree := .nil
noncomputable def R13abbab_q : Bool := tall (refOK cpF 13) R13abbab
#ktime R13abbab_q
def R13abba : Tree := .node [113184,262144,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] R13abbaa R13abbab
noncomputable def R13abba_q : Bool := refOK cpF 13 [113184,262144,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime R13abba_q
def R13abbba : Tree := (.node [113184,278528,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def R13abbba_q : Bool := tall (refOK cpF 13) R13abbba
#ktime R13abbba_q
def R13abbbb : Tree := .nil
noncomputable def R13abbbb_q : Bool := tall (refOK cpF 13) R13abbbb
#ktime R13abbbb_q
def R13abbb : Tree := .node [113184,311296,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] R13abbba R13abbbb
noncomputable def R13abbb_q : Bool := refOK cpF 13 [113184,311296,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968]
#ktime R13abbb_q
def R13abb : Tree := .node [113184,278528,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] R13abba R13abbb
noncomputable def R13abb_q : Bool := refOK cpF 13 [113184,278528,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968]
#ktime R13abb_q
def R13ab : Tree := .node [81920,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] R13aba R13abb
noncomputable def R13ab_q : Bool := refOK cpF 13 [81920,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime R13ab_q
def R13a : Tree := .node [36896,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] R13aa R13ab
noncomputable def R13a_q : Bool := refOK cpF 13 [36896,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime R13a_q
def R13baaaa : Tree := (.node [113184,430348,589824,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def R13baaaa_q : Bool := tall (refOK cpF 13) R13baaaa
#ktime R13baaaa_q
def R13baaab : Tree := .nil
noncomputable def R13baaab_q : Bool := tall (refOK cpF 13) R13baaab
#ktime R13baaab_q
def R13baaa : Tree := .node [113184,430348,589824,902208,3227782,5521457,8532035,11083800,13501056,15731968] R13baaaa R13baaab
noncomputable def R13baaa_q : Bool := refOK cpF 13 [113184,430348,589824,902208,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime R13baaa_q
def R13baaba : Tree := (.node [113184,430348,786432,902208,3227782,5521457,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def R13baaba_q : Bool := tall (refOK cpF 13) R13baaba
#ktime R13baaba_q
def R13baabb : Tree := .nil
noncomputable def R13baabb_q : Bool := tall (refOK cpF 13) R13baabb
#ktime R13baabb_q
def R13baab : Tree := .node [113184,430348,902208,3227782,3658126,5521457,5689661,8532035,11083800,13501056,15731968] R13baaba R13baabb
noncomputable def R13baab_q : Bool := refOK cpF 13 [113184,430348,902208,3227782,3658126,5521457,5689661,8532035,11083800,13501056,15731968]
#ktime R13baab_q
def R13baa : Tree := .node [113184,430348,786432,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] R13baaa R13baab
noncomputable def R13baa_q : Bool := refOK cpF 13 [113184,430348,786432,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968]
#ktime R13baa_q
def R13bab : Tree := (.node [113184,430348,902208,3227782,5521457,5689661,8532035,9434179,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,5689661,6280573,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,5689661,5765949,8532035,11083800,13501056,15731968] .nil .nil) .nil) (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,11396184,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,11123256,13501056,15731968] .nil .nil) .nil))
noncomputable def R13bab_q : Bool := tall (refOK cpF 13) R13bab
#ktime R13bab_q
def R13ba : Tree := .node [113184,430348,902208,3227782,3658126,5521457,8532035,11083800,13501056,15731968] R13baa R13bab
noncomputable def R13ba_q : Bool := refOK cpF 13 [113184,430348,902208,3227782,3658126,5521457,8532035,11083800,13501056,15731968]
#ktime R13ba_q
def R13bbaa : Tree := (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,13616832,15731968] (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,11759815,13501056,15731968] .nil .nil) .nil)
noncomputable def R13bbaa_q : Bool := tall (refOK cpF 13) R13bbaa
#ktime R13bbaa_q
def R13bbaba : Tree := (.node [113184,430348,902208,3227782,5521457,5765949,8532035,11083800,13501056,15731968] .nil .nil)
noncomputable def R13bbaba_q : Bool := tall (refOK cpF 13) R13bbaba
#ktime R13bbaba_q
def R13bbabb : Tree := .nil
noncomputable def R13bbabb_q : Bool := tall (refOK cpF 13) R13bbabb
#ktime R13bbabb_q
def R13bbab : Tree := .node [113184,430348,902208,3227782,5521457,6280573,8532035,11083800,13501056,15731968] R13bbaba R13bbabb
noncomputable def R13bbab_q : Bool := refOK cpF 13 [113184,430348,902208,3227782,5521457,6280573,8532035,11083800,13501056,15731968]
#ktime R13bbab_q
def R13bba : Tree := .node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968,16773437] R13bbaa R13bbab
noncomputable def R13bba_q : Bool := refOK cpF 13 [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968,16773437]
#ktime R13bba_q
def R13bbbaa : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11083800,11396184,13501056,15731968] .nil .nil)
noncomputable def R13bbbaa_q : Bool := tall (refOK cpF 13) R13bbbaa
#ktime R13bbbaa_q
def R13bbbab : Tree := .nil
noncomputable def R13bbbab_q : Bool := tall (refOK cpF 13) R13bbbab
#ktime R13bbbab_q
def R13bbba : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11083800,11514140,13501056,15731968] R13bbbaa R13bbbab
noncomputable def R13bbba_q : Bool := refOK cpF 13 [113184,430348,902208,3227782,5521457,8532035,11083800,11514140,13501056,15731968]
#ktime R13bbba_q
def R13bbbba : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13616832,15731968] .nil .nil)
noncomputable def R13bbbba_q : Bool := tall (refOK cpF 13) R13bbbba
#ktime R13bbbba_q
def R13bbbbb : Tree := .nil
noncomputable def R13bbbbb_q : Bool := tall (refOK cpF 13) R13bbbbb
#ktime R13bbbbb_q
def R13bbbb : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16773437] R13bbbba R13bbbbb
noncomputable def R13bbbb_q : Bool := refOK cpF 13 [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16773437]
#ktime R13bbbb_q
def R13bbb : Tree := .node [113184,430348,902208,3227782,5521457,8532035,11083800,11759815,13501056,15731968] R13bbba R13bbbb
noncomputable def R13bbb_q : Bool := refOK cpF 13 [113184,430348,902208,3227782,5521457,8532035,11083800,11759815,13501056,15731968]
#ktime R13bbb_q
def R13bb : Tree := .node [113184,430348,902208,3227782,5521457,8532035,9434179,11083800,13501056,15731968] R13bba R13bbb
noncomputable def R13bb_q : Bool := refOK cpF 13 [113184,430348,902208,3227782,5521457,8532035,9434179,11083800,13501056,15731968]
#ktime R13bb_q
def R13b : Tree := .node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,11514140,13501056,15731968] R13ba R13bb
noncomputable def R13b_q : Bool := refOK cpF 13 [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,11514140,13501056,15731968]
#ktime R13b_q
def R13 : Tree := .node [113184,311296,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] R13a R13b
noncomputable def R13_q : Bool := refOK cpF 13 [113184,311296,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968]
#ktime R13_q
def T14 : Tree := (.node [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.node [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .nil .nil) .nil)
noncomputable def T14_q : Bool := tall (expFast false (RP PR T13 R13 13) T13 13) T14
#ktime T14_q
noncomputable def start_q : Bool := subsAll base10 (closedS T14 14)
#ktime start_q
end PEqualNP.Outside.L_meta_3420

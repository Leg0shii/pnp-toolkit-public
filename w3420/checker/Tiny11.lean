import Mathlib
import PEqualNP.Defs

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
inductive Tree : Type
  | L : Tree
  | N : Tree → List ℕ → Tree → Tree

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

def Tree.has : Tree → List ℕ → Bool
  | Tree.L, _ => false
  | Tree.N l key r, x =>
    match lcmp x key with
    | Ordering.lt => l.has x
    | Ordering.eq => true
    | Ordering.gt => r.has x

def Tree.all (p : List ℕ → Bool) : Tree → Bool
  | Tree.L => true
  | Tree.N l key r => p key && l.all p && r.all p

theorem Tree.has_all (p : List ℕ → Bool) : ∀ (t : Tree) (x : List ℕ), t.all p = true →
    t.has x = true → p x = true := by
  intro t
  induction t with
  | L => intro x _ h; simp [Tree.has] at h
  | N l key r ihl ihr =>
    intro x ha hh
    simp only [Tree.all, Bool.and_eq_true] at ha
    unfold Tree.has at hh
    cases hc : lcmp x key
    · rw [hc] at hh; exact ihl x ha.1.2 hh
    · rw [lcmp_eq x key hc]; exact ha.1.1
    · rw [hc] at hh; exact ihr x ha.2 hh

/-- `closed`: the state `l` with `k` steps left certainly cannot reach the target. -/
def closed (prev : Tree) (k : ℕ) (l : List ℕ) : Bool :=
  Nat.blt (Nat.succ k) l.length || !(covR (orR l)) || (Nat.beq k 0 && !(allFinal l)) || prev.has l

def Inv (m : Bool) (prev : Tree) (k : ℕ) : Prop :=
  ∀ x : List ℕ, prev.has x = true → ¬ Reach m x.toFinset k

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

def lastOK (prev : Tree) (k : ℕ) (l : List ℕ) : Bool :=
  (Nat.beq k 0 && !(allFinal l)) || prev.has l

theorem lastOK_sound {m : Bool} {prev : Tree} {k : ℕ} {l : List ℕ}
    (hinv : Inv m prev k) (h : lastOK prev k l = true) : ¬ Reach m l.toFinset k := by
  intro hR
  simp only [lastOK, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with h | h
  · have hk : k = 0 := Nat.eq_of_beq_eq_true h.1
    subst hk
    exact notFinal h.2 hR.zero
  · exact hinv l h hR

/-- one successor: size test `sz`, cover test on the rectangle union `c`, then table lookup. -/
def sOK (prev : Tree) (k : ℕ) (l : List ℕ) (u v w : ℕ) (sz : Bool) (c : ℕ) (ka kb : Bool) : Bool :=
  sz || !(covR c) || lastOK prev k (ins w (l.filter (remF ka kb u v)))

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

def opOK2 (prev : Tree) (k : ℕ) (l : List ℕ) (u ru v rv w c : ℕ) : Bool :=
  sOK prev k l u v w (Nat.blt (Nat.add k 2) l.length) c false false &&
  sOK prev k l u v w (Nat.blt (Nat.succ k) l.length) (Nat.lor c rv) false true &&
  sOK prev k l u v w (Nat.blt (Nat.succ k) l.length) (Nat.lor c ru) true false &&
  sOK prev k l u v w (Nat.blt k l.length) (Nat.lor c (Nat.lor ru rv)) true true

def opOK (m : Bool) (prev : Tree) (k : ℕ) (l : List ℕ) (u ru v rv ro w : ℕ) : Bool :=
  blkAny m w base12 || blkAny m w l || opOK2 prev k l u ru v rv w (Nat.lor (rectW w) ro)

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

def pairOK (m : Bool) (prev : Tree) (k : ℕ) (l : List ℕ) (u v : ℕ) : Bool :=
  opOK m prev k l u (rectW u) v (rectW v) (orEx u v l) (Nat.land u v) &&
  opOK m prev k l u (rectW u) v (rectW v) (orEx u v l) (Nat.lor u v)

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

theorem pair_sound {m : Bool} {prev : Tree} {k : ℕ} {l : List ℕ} {u v : ℕ}
    (hinv : Inv m prev k) (hnd : l.Nodup) (hp : pairOK m prev k l u v = true)
    (hu : u ∈ l) (hv : v ∈ l)
    (ka kb : Bool) (w : ℕ) (hw : w = u &&& v ∨ w = u ||| v)
    (hd : ∀ d ∈ l, blk m w d = false) (hb : ∀ d ∈ base12, blk m w d = false) :
    ¬ Reach m (insert w (l.toFinset.filter
      (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k := by
  intro hR
  simp only [pairOK, Bool.and_eq_true] at hp
  have hop : opOK m prev k l u (rectW u) v (rectW v) (orEx u v l) w = true := by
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
  have key : ∀ (sz : Bool) (c : ℕ), sOK prev k l u v w sz c ka kb = true →
      (sz = true → False) → (∀ p, p < 144 → c.testBit p = true) → False := by
    intro sz c h h1 h2
    simp only [sOK, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with (h | h) | h
    · exact h1 h
    · rw [covR_of c h2] at h; exact Bool.noConfusion h
    · rw [← hfs] at hR; exact lastOK_sound hinv h hR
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

def expOK (m : Bool) (prev : Tree) (k : ℕ) (l : List ℕ) : Bool :=
  sortedB l && !(allFinal l) && pairsAll (pairOK m prev k l) l

theorem expOK_sound {m : Bool} {prev : Tree} {k : ℕ} {l : List ℕ} (hinv : Inv m prev k)
    (h : expOK m prev k l = true) : ¬ Reach m l.toFinset (k + 1) := by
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
    · exact pair_sound hinv hnd h1 hu' hv' ka kb w hw hd' hb hR'
    · have hw2 : w = v &&& u ∨ w = v ||| u := by
        rw [Nat.and_comm v u, Nat.or_comm v u]; exact hw
      have hfe : (l.toFinset.filter (fun x => (kb = true ∨ x ≠ v) ∧ (ka = true ∨ x ≠ u))) =
          (l.toFinset.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) := by
        ext x
        simp only [Finset.mem_filter]
        tauto
      have := pair_sound hinv hnd h1 hv' hu' kb ka w hw2 hd' hb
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
  @Tree.rec (fun _ => Bool) false
    (fun _ key _ ihl ihr => @Ordering.rec (fun _ => Bool) ihl true ihr (lcmp' x key)) t

theorem has'_eq (t : Tree) (x : List ℕ) : has' t x = t.has x := by
  induction t with
  | L => rfl
  | N l key r ihl ihr =>
    show @Ordering.rec (fun _ => Bool) (has' l x) true (has' r x) (lcmp' x key) = Tree.has (Tree.N l key r) x
    rw [ihl, ihr, lcmp'_eq]
    cases h : lcmp x key <;> rw [Tree.has, h]

noncomputable def lastOK' (prev : Tree) (k : ℕ) (l : List ℕ) : Bool :=
  bor (band (Nat.beq k 0) (bnot (allFinal' l))) (has' prev l)

theorem lastOK'_eq (prev : Tree) (k : ℕ) (l : List ℕ) : lastOK' prev k l = lastOK prev k l := by
  unfold lastOK' lastOK
  rw [bor_eq, band_eq, bnot_eq, allFinal'_eq, has'_eq]

def covR' (c : ℕ) : Bool := Nat.beq (Nat.land c full) full

noncomputable def sOK' (prev : Tree) (k : ℕ) (l : List ℕ) (u v w : ℕ) (sz : Bool) (c : ℕ) (ka kb : Bool) : Bool :=
  bor (bor sz (bnot (covR' c))) (lastOK' prev k (ins' w (filt' ka kb u v l)))

theorem sOK'_eq (prev : Tree) (k : ℕ) (l : List ℕ) (u v w : ℕ) (sz : Bool) (c : ℕ) (ka kb : Bool) :
    sOK' prev k l u v w sz c ka kb = sOK prev k l u v w sz c ka kb := by
  unfold sOK' sOK
  rw [bor_eq, bor_eq, bnot_eq, lastOK'_eq, ins'_eq, filt'_eq]
  rfl

def len' (l : List ℕ) : ℕ := @List.rec ℕ (fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) l

theorem len'_eq (l : List ℕ) : len' l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => show Nat.succ (len' l) = _; rw [ih]; rfl

noncomputable def opOK2' (prev : Tree) (k : ℕ) (l : List ℕ) (u ru v rv w c : ℕ) : Bool :=
  band (band (band
    (sOK' prev k l u v w (Nat.blt (Nat.add k 2) (len' l)) c false false)
    (sOK' prev k l u v w (Nat.blt (Nat.succ k) (len' l)) (Nat.lor c rv) false true))
    (sOK' prev k l u v w (Nat.blt (Nat.succ k) (len' l)) (Nat.lor c ru) true false))
    (sOK' prev k l u v w (Nat.blt k (len' l)) (Nat.lor c (Nat.lor ru rv)) true true)

theorem opOK2'_eq (prev : Tree) (k : ℕ) (l : List ℕ) (u ru v rv w c : ℕ) :
    opOK2' prev k l u ru v rv w c = opOK2 prev k l u ru v rv w c := by
  unfold opOK2' opOK2
  simp only [band_eq, sOK'_eq, len'_eq]

noncomputable def opOK' (m : Bool) (prev : Tree) (k : ℕ) (l : List ℕ) (u ru v rv ro w : ℕ) : Bool :=
  bor (bor (blkAny' m w base12) (blkAny' m w l))
    (opOK2' prev k l u ru v rv w (Nat.lor (rectW' w) ro))

theorem opOK'_eq (m : Bool) (prev : Tree) (k : ℕ) (l : List ℕ) (u ru v rv ro w : ℕ) :
    opOK' m prev k l u ru v rv ro w = opOK m prev k l u ru v rv ro w := by
  unfold opOK' opOK
  simp only [bor_eq, blkAny'_eq, opOK2'_eq, rectW'_eq]

noncomputable def pairOK' (m : Bool) (prev : Tree) (k : ℕ) (l : List ℕ) (u v : ℕ) : Bool :=
  band (opOK' m prev k l u (rectW' u) v (rectW' v) (orEx' u v l) (Nat.land u v))
    (opOK' m prev k l u (rectW' u) v (rectW' v) (orEx' u v l) (Nat.lor u v))

theorem pairOK'_eq (m : Bool) (prev : Tree) (k : ℕ) (l : List ℕ) (u v : ℕ) :
    pairOK' m prev k l u v = pairOK m prev k l u v := by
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

noncomputable def expOK' (m : Bool) (prev : Tree) (k : ℕ) (l : List ℕ) : Bool :=
  band (band (sortedB l) (bnot (allFinal' l))) (pairsAll' (pairOK' m prev k l) l)

theorem expOK'_eq (m : Bool) (prev : Tree) (k : ℕ) (l : List ℕ) :
    expOK' m prev k l = expOK m prev k l := by
  unfold expOK' expOK
  have : pairOK' m prev k l = pairOK m prev k l := by
    funext u v; exact pairOK'_eq m prev k l u v
  rw [band_eq, band_eq, bnot_eq, allFinal'_eq, pairsAll'_eq, this]

/-- `expOK'` with every auxiliary definition unfolded (one closed term for the kernel). -/
noncomputable def expFastSub : {f : Bool → Tree → ℕ → List ℕ → Bool // f = expOK'} := by
  refine ⟨?f, ?h⟩
  case h =>
    delta expOK' pairsAll' allB' pairOK' opOK' opOK2' sOK' len' covR' lastOK' has' lcmp' filt' ins'
      allFinal' orEx' rectW' rect' tb' blkAny' blk' domN' band bor bnot full base12 base10
    beta_reduce
    exact rfl

noncomputable def expFast : Bool → Tree → ℕ → List ℕ → Bool := expFastSub.1

theorem expFast_eq (m : Bool) (prev : Tree) (k : ℕ) : expFast m prev k = expOK m prev k := by
  funext l
  have : expFast = expOK' := expFastSub.2
  rw [this]
  exact expOK'_eq m prev k l

theorem level_fast {m : Bool} {prev T : Tree} {k : ℕ} (hinv : Inv m prev k)
    (h : T.all (expFast m prev k) = true) : Inv m T (k + 1) := by
  rw [expFast_eq] at h
  intro x hx
  exact expOK_sound hinv (Tree.has_all _ T x h hx)

theorem level_sound {m : Bool} {prev T : Tree} {k : ℕ} (hinv : Inv m prev k)
    (h : T.all (expOK m prev k) = true) : Inv m T (k + 1) := by
  intro x hx
  exact expOK_sound hinv (Tree.has_all _ T x h hx)

theorem Tree.all_node (p : List ℕ → Bool) (l r : Tree) (key : List ℕ) (h1 : l.all p = true)
    (h2 : p key = true) (h3 : r.all p = true) : (Tree.N l key r).all p = true := by
  simp only [Tree.all, h1, h2, h3]; rfl

theorem inv_leaf (m : Bool) : Inv m Tree.L 0 := by
  intro x hx
  simp [Tree.has] at hx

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

def checkLv (m : Bool) (n : ℕ) : ℕ → Tree → List Tree → Bool
  | k, prev, [] => Nat.beq k n && subsAll base10 (closed prev k)
  | k, prev, T :: rest => T.all (expOK m prev k) && checkLv m n (Nat.succ k) T rest

/-- the monolithic checker: `c` lists, for `k = 1, 2, ..., n` steps left, the table of states. -/
def check (m : Bool) (n : ℕ) (c : List Tree) : Bool := checkLv m n 0 Tree.L c

theorem checkLv_sound (m : Bool) (n : ℕ) : ∀ (c : List Tree) (k : ℕ) (prev : Tree),
    Inv m prev k → checkLv m n k prev c = true → NoStart m n := by
  intro c
  induction c with
  | nil =>
    intro k prev hinv h
    simp only [checkLv, Bool.and_eq_true] at h
    have hk : k = n := Nat.eq_of_beq_eq_true h.1
    subst hk
    exact start_sound hinv h.2
  | cons T rest ih =>
    intro k prev hinv h
    simp only [checkLv, Bool.and_eq_true] at h
    exact ih (k + 1) T (level_sound hinv h.1) h.2

theorem check_sound {m : Bool} {n : ℕ} {c : List Tree} (h : check m n c = true) : NoStart m n :=
  checkLv_sound m n c 0 Tree.L (inv_leaf m) h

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
    (∀ x ∈ L, x ∈ base10 ∨ x ∈ s) → Reach m L k →
    ∃ L0 : Finset ℕ, (∀ x ∈ L0, x ∈ base10) ∧ Reach m L0 (k + s.length) := by
  induction h with
  | nil =>
    intro L k hL hR
    exact ⟨L, fun x hx => (hL x hx).resolve_right (by simp), hR⟩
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
      have hR' : Reach m (insert u (insert v (L.erase w))) (k + 1) := by
        refine Reach.step _ k u v w (decide (u ∈ L)) (decide (v ∈ L)) (by simp) (by simp) hw
          (fun d hd => hdom d (hsub d (hL' d hd)))
          (fun d hd => hdom d (List.mem_append_left _ hd)) ?_
        rw [hEq]; exact hR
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
      obtain ⟨L0, hL0, hR0⟩ := ih L k hL' hR
      exact ⟨L0, hL0, hR0.mono⟩

/-- Nat-level conclusion: no trace of length at most `n` contains 4095. -/
theorem no_trace {m : Bool} {n : ℕ} (h : NoStart m n) {s : List ℕ}
    (hs : Tr m s) (hlen : s.length ≤ n) : 4095 ∉ s := by
  intro hmem
  obtain ⟨L0, hL0, hR0⟩ := hs.reach {4095} 0
    (fun x hx => Or.inr (Finset.mem_singleton.mp hx ▸ hmem)) (Reach.done 0)
  exact h L0 hL0 (hR0.mono_le (by omega))

-- bridge to `BitVec 24`

theorem dom_bridge (a d : BitVec 24) :
    ((a &&& 4095) &&& ~~~d = 0 ∧ (d &&& ~~~a) &&& 16773120 = 0) ↔ domN a.toNat d.toNat = true := by
  have e1 : Nat.land (Nat.land a.toNat 4095) (Nat.sub 16777215 d.toNat) =
      ((a &&& 4095) &&& ~~~d).toNat := by
    simp only [BitVec.toNat_and, BitVec.toNat_not]; rfl
  have e2 : Nat.land (Nat.land d.toNat (Nat.sub 16777215 a.toNat)) 16773120 =
      ((d &&& ~~~a) &&& 16773120).toNat := by
    simp only [BitVec.toNat_and, BitVec.toNat_not]; rfl
  unfold domN
  rw [e1, e2, Bool.and_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2]; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h1),
      BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h2)⟩

def baseBV : List (BitVec 24) :=
  0 :: 16777215 :: [5521457, 8532035, 3227782, 430348, 11083800, 113184, 902208, 13501056,
    15731968, 5689661]

theorem baseBV_mem {x : BitVec 24} (h : x ∈ baseBV) : x.toNat ∈ base12 := by
  simp only [baseBV, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem base12_mem {y : ℕ} (h : y ∈ base12) :
    BitVec.ofNat 24 y ∈ baseBV ∧ (BitVec.ofNat 24 y).toNat = y := by
  simp only [base12, base10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp [baseBV], rfl⟩

theorem search_sound (n : ℕ) (hc : NoStart true n) :
    ¬ ∃ t : List (BitVec 24), let B : List (BitVec 24) := 0 :: 16777215 :: [5521457, 8532035, 3227782, 430348, 11083800, 113184, 902208, 13501056, 15731968, 5689661];
      t.length ≤ n ∧ (4095 : BitVec 24) ∈ t ∧ ∀ (j : ℕ) (hj : j < t.length),
        (∀ d ∈ B ++ t.take j, ¬ ((t[j] &&& 4095) &&& ~~~d = 0 ∧ (d &&& ~~~t[j]) &&& 16773120 = 0)) ∧
        ∃ u ∈ B ++ t.take j, ∃ v ∈ B ++ t.take j, t[j] = u &&& v ∨ t[j] = u ||| v := by
  rintro ⟨t, hlen, hmem, H⟩
  have hmap : ∀ (j : ℕ) (x : BitVec 24), x ∈ baseBV ++ t.take j →
      x.toNat ∈ base12 ++ (t.take j).map BitVec.toNat := by
    intro j x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (baseBV_mem hx)
    · exact List.mem_append_right _ (List.mem_map_of_mem hx)
  have hmap' : ∀ (j : ℕ) (y : ℕ), y ∈ base12 ++ (t.take j).map BitVec.toNat →
      ∃ x ∈ baseBV ++ t.take j, x.toNat = y := by
    intro j y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact ⟨_, List.mem_append_left _ (base12_mem hy).1, (base12_mem hy).2⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact ⟨x, List.mem_append_right _ hx, rfl⟩
  have htr : ∀ j : ℕ, j ≤ t.length → Tr true ((t.take j).map BitVec.toNat) := by
    intro j
    induction j with
    | zero => intro _; exact Tr.nil
    | succ j ih =>
      intro hj
      have hj' : j < t.length := hj
      rw [List.take_succ_eq_append_getElem hj', List.map_append]
      obtain ⟨hd, u, hu, v, hv, huv⟩ := H j hj'
      refine Tr.snoc _ _ (ih (Nat.le_of_lt hj')) (t[j]).isLt ?_ ?_
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := hmap' j y hy
        have := hd x hx
        rw [dom_bridge] at this
        simpa [blk] using this
      · refine ⟨u.toNat, hmap j u hu, v.toNat, hmap j v hv, ?_⟩
        rcases huv with h | h
        · left; rw [h, BitVec.toNat_and]
        · right; rw [h, BitVec.toNat_or]
  have hT := htr t.length le_rfl
  rw [List.take_length] at hT
  refine no_trace hc hT (by simpa using hlen) ?_
  exact List.mem_map.mpr ⟨4095, hmem, rfl⟩

def T1 : Tree := .L
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T1_ok : Tree.all (expFast true Tree.L 0) T1 = true := by decide +kernel
def T2 : Tree := .L
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T2_ok : Tree.all (expFast true T1 1) T2 = true := by decide +kernel
def T3 : Tree := .L
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T3_ok : Tree.all (expFast true T2 2) T3 = true := by decide +kernel
def T4 : Tree := .L
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T4_ok : Tree.all (expFast true T3 3) T4 = true := by decide +kernel
def T5 : Tree := .L
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T5_ok : Tree.all (expFast true T4 4) T5 = true := by decide +kernel
def T6 : Tree := .L
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T6_ok : Tree.all (expFast true T5 5) T6 = true := by decide +kernel
def T7a : Tree := (.N (.N (.N (.N (.N (.N .L [57,113184,430348,902208,3227782,8532035,13501056,15731968] .L) [284,113184,902208,3227782,5521457,8532035,13501056,15731968] (.N .L [664,113184,430348,902208,3227782,5521457,8532035,15731968] .L)) [1112,113184,430348,3227782,5521457,8532035,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532051,13501056,15731976] .L) [113184,430348,902208,3227782,5521457,8532051,13501056,15731992] .L)) [113184,430348,902208,3227782,5521457,8532059,13501056,15731976] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532059,13501056,15731992] .L) [113184,430348,902208,3227782,5521457,8532059,13501080,15731992] (.N .L [113184,430348,902208,3227782,5521457,8532163,11083800,15732480] .L)) [113184,430348,902208,3227782,5521457,8532675,11083800,15732608] (.N (.N .L [113184,430348,902208,3227782,5521465,8532059,13501056,15731968] .L) [113184,430348,902208,3227782,5521465,8532059,13501056,15731992] .L))) [113184,430348,902208,3227782,5521465,8532059,13501080,15731968] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521969,8532163,11083800,15731968] .L) [113184,430348,902208,3227782,5522097,8532035,11084440,15731968] (.N .L [113184,430348,902208,3227782,5522097,8532675,11083800,15731968] .L)) [113184,430348,902208,3227790,5521457,8532051,13501056,15731968] (.N (.N .L [113184,430348,902208,3227790,5521457,8532059,13501056,15731968] .L) [113184,430348,902208,3227806,5521457,8532035,13501072,15731968] .L)) [113184,430348,902208,3227806,5521457,8532035,13501080,15731968] (.N (.N (.N .L [113184,430348,902208,3227806,5521457,8532035,13501080,15731992] .L) [113184,430348,902208,3227806,5521457,8532051,13501056,15731968] (.N .L [113184,430348,902208,3227806,5521457,8532059,13501056,15731968] .L)) [113184,430348,902208,3227806,5521457,8532059,13501056,15731992] (.N (.N .L [113184,430348,902208,3227806,5521457,8532059,13501080,15731968] .L) [113184,430348,902208,3227806,5521465,8532035,13501080,15731968] .L)))) [113184,430348,902208,3227806,5521465,8532059,13501056,15731968] (.N (.N (.N (.N (.N .L [113184,430348,902208,3228294,5521457,8532675,11083800,15731968] .L) [113184,430348,902216,3227782,5521457,8532059,13501056,15731968] (.N .L [113184,430348,902224,3227782,5521457,8532035,13501056,15731992] .L)) [113184,430348,902232,3227782,5521457,8532035,13501056,15731992] (.N (.N .L [113184,430348,902232,3227782,5521457,8532035,13501080,15731992] .L) [113184,430348,902232,3227782,5521457,8532059,13501056,15731968] .L)) [113184,430348,902232,3227782,5521457,8532059,13501056,15731992] (.N (.N (.N .L [113184,430348,902232,3227782,5521457,8532059,13501080,15731968] .L) [113184,430348,902232,3227782,5521465,8532035,13501056,15731992] (.N .L [113184,430348,902232,3227782,5521465,8532059,13501056,15731968] .L)) [113184,430348,902232,3227806,5521457,8532035,13501056,15731992] (.N (.N .L [113184,430348,902232,3227806,5521457,8532035,13501080,15731968] .L) [113184,430348,902232,3227806,5521457,8532059,13501056,15731968] .L))) [113184,430348,902848,3227782,5521457,8532035,11083800,15732608] (.N (.N (.N (.N .L [113184,430348,902848,3227782,5521457,8532675,11083800,15731968] .L) [113184,430348,3227782,5522545,8532035,11084888,13501056,15731968] (.N .L [113184,430348,3227782,5522545,8533059,11083800,13501056,15731968] .L)) [113184,430348,3228870,5521457,8532035,11083800,13502144,15731968] (.N (.N .L [113184,430348,3228870,5521457,8533059,11083800,13501056,15731968] .L) [113184,430364,902208,3227782,5521457,8532035,13501056,15731992] .L)) [113184,430364,902208,3227782,5521457,8532035,13501080,15731992] (.N (.N (.N .L [113184,430364,902208,3227782,5521457,8532059,13501056,15731992] .L) [113184,430364,902208,3227782,5521465,8532035,13501056,15731992] (.N .L [113184,430364,902208,3227782,5521465,8532059,13501056,15731968] .L)) [113184,430364,902208,3227806,5521457,8532035,13501056,15731968] (.N (.N .L [113184,430364,902208,3227806,5521457,8532035,13501056,15731992] .L) [113184,430364,902208,3227806,5521457,8532035,13501080,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T7a_ok : Tree.all (expFast true T6 6) T7a = true := by decide +kernel
def T7b : Tree := (.N (.N (.N (.N (.N (.N .L [113184,430364,902208,3227806,5521465,8532035,13501056,15731968] .L) [113184,430364,902232,3227782,5521457,8532035,13501056,15731992] (.N .L [113184,430364,902232,3227782,5521457,8532059,13501056,15731968] .L)) [113184,430364,902232,3227806,5521457,8532035,13501056,15731968] (.N (.N .L [113184,430476,902208,3227782,5521457,8532035,11083800,15732480] .L) [113184,430476,902208,3227782,5521969,8532035,11083800,15731968] .L)) [113184,430988,902208,3227782,5521457,8532035,11083800,15732608] (.N (.N (.N .L [113184,430988,902208,3227782,5521457,8532035,11084440,15731968] .L) [113184,430988,902208,3227782,5522097,8532035,11083800,15731968] (.N .L [113184,430988,902208,3228294,5521457,8532035,11083800,15731968] .L)) [113184,431372,3227782,5521521,8532035,11083800,13501056,15731968] (.N (.N .L [113184,431372,3227846,5521457,8532035,11083800,13501056,15731968] .L) [113184,431436,3227782,5521457,8532035,11083800,13501056,15732032] .L))) [113184,431436,3227782,5521457,8532035,11084888,13501056,15731968] (.N (.N (.N (.N .L [113184,431436,3227782,5522545,8532035,11083800,13501056,15731968] .L) [113184,431436,3228870,5521457,8532035,11083800,13501056,15731968] (.N .L [113200,430348,902208,3227782,5521457,8532035,13501056,15731976] .L)) [113200,430348,902208,3227782,5521457,8532035,13501056,15731992] (.N (.N .L [113200,430348,902208,3227790,5521457,8532035,13501056,15731968] .L) [113200,430348,902208,3227806,5521457,8532035,13501056,15731968] .L)) [113208,430348,902208,3227782,5521457,8532035,13501056,15731976] (.N (.N (.N .L [113208,430348,902208,3227782,5521457,8532035,13501056,15731992] .L) [113208,430348,902208,3227782,5521457,8532035,13501064,15731968] (.N .L [113208,430348,902208,3227782,5521457,8532035,13501080,15731968] .L)) [113208,430348,902208,3227782,5521457,8532035,13501080,15731992] (.N (.N .L [113208,430348,902208,3227782,5521457,8532059,13501056,15731992] .L) [113208,430348,902208,3227782,5521457,8532059,13501080,15731968] .L)))) [113208,430348,902208,3227782,5521465,8532035,13501056,15731968] (.N (.N (.N (.N (.N .L [113208,430348,902208,3227782,5521465,8532035,13501056,15731992] .L) [113208,430348,902208,3227782,5521465,8532035,13501080,15731968] (.N .L [113208,430348,902208,3227782,5521465,8532059,13501056,15731968] .L)) [113208,430348,902208,3227790,5521457,8532035,13501056,15731968] (.N (.N .L [113208,430348,902208,3227806,5521457,8532035,13501056,15731968] .L) [113208,430348,902208,3227806,5521457,8532035,13501056,15731992] .L)) [113208,430348,902208,3227806,5521457,8532035,13501080,15731968] (.N (.N (.N .L [113208,430348,902208,3227806,5521457,8532059,13501056,15731968] .L) [113208,430348,902208,3227806,5521465,8532035,13501056,15731968] (.N .L [113208,430348,902232,3227782,5521457,8532035,13501056,15731992] .L)) [113208,430348,902232,3227782,5521457,8532035,13501080,15731968] (.N (.N .L [113208,430348,902232,3227782,5521457,8532059,13501056,15731968] .L) [113208,430348,902232,3227782,5521465,8532035,13501056,15731968] .L))) [113208,430348,902232,3227806,5521457,8532035,13501056,15731968] (.N (.N (.N (.N .L [113208,430364,902208,3227782,5521457,8532035,13501056,15731992] .L) [113208,430364,902208,3227782,5521457,8532035,13501080,15731968] (.N .L [113208,430364,902208,3227782,5521465,8532035,13501056,15731968] .L)) [113208,430364,902208,3227806,5521457,8532035,13501056,15731968] (.N (.N .L [113312,430348,902208,3227782,5521457,8532035,11083800,15732608] .L) [113312,430348,902208,3227782,5522097,8532035,11083800,15731968] .L)) [114208,430348,3227782,5521521,8532035,11083800,13501056,15731968] (.N (.N (.N .L [114208,430348,3227846,5521457,8532035,11083800,13501056,15731968] .L) [114272,430348,3227782,5521457,8532035,11083800,13501056,15732032] .L) [114272,430348,3227782,5521457,8532035,11083800,13502144,15731968] (.N (.N .L [114272,430348,3227782,5522545,8532035,11083800,13501056,15731968] .L) [114272,430348,3228870,5521457,8532035,11083800,13501056,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T7b_ok : Tree.all (expFast true T6 6) T7b = true := by decide +kernel
def T7 : Tree := .N T7a [113184,430364,902208,3227806,5521457,8532059,13501056,15731968] T7b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T7_ok : Tree.all (expFast true T6 6) T7 = true :=
  Tree.all_node _ _ _ _ T7a_ok (by decide +kernel) T7b_ok
def T8aaaa : Tree := (.N (.N (.N (.N (.N (.N .L [8,113184,430348,902208,3227782,5521457,8532051,13501056,15731968] .L) [8,113184,430348,902208,3227782,5521457,8532059,13501056,15731968] (.N .L [8,113200,430348,902208,3227782,5521457,8532035,13501056,15731968] .L)) [8,113208,430348,902208,3227782,5521457,8532035,13501056,15731968] (.N (.N .L [16,113184,430348,902208,3227782,5521457,8532035,13501056,15731976] .L) [16,113184,430348,902208,3227782,5521457,8532035,13501056,15731992] .L)) [16,113184,430348,902208,3227790,5521457,8532035,13501056,15731968] (.N (.N (.N .L [16,113184,430348,902208,3227806,5521457,8532035,13501056,15731968] .L) [24,33,113184,430348,902208,3227782,8532035,13501056,15731968] .L) [24,260,113184,902208,3227782,5521457,8532035,13501056,15731968] (.N (.N .L [24,640,113184,430348,902208,3227782,5521457,8532035,15731968] .L) [24,1088,113184,430348,3227782,5521457,8532035,13501056,15731968] .L))) [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.N (.N (.N (.N .L [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731969] .L) [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731970] (.N .L [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731972] .L)) [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731976] (.N (.N .L [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731984] .L) [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731992] .L)) [24,113184,430348,902208,3227782,5521457,8532035,13501056,15732000] (.N (.N (.N .L [24,113184,430348,902208,3227782,5521457,8532035,13501056,15732032] .L) [24,113184,430348,902208,3227782,5521457,8532035,13501056,15732096] .L) [24,113184,430348,902208,3227782,5521457,8532035,13501056,15732480] (.N (.N .L [24,113184,430348,902208,3227782,5521457,8532035,13501057,15731968] .L) [24,113184,430348,902208,3227782,5521457,8532035,13501058,15731968] .L)))) [24,113184,430348,902208,3227782,5521457,8532035,13501060,15731968] (.N (.N (.N (.N (.N .L [24,113184,430348,902208,3227782,5521457,8532035,13501064,15731968] .L) [24,113184,430348,902208,3227782,5521457,8532035,13501072,15731968] (.N .L [24,113184,430348,902208,3227782,5521457,8532035,13501080,15731968] .L)) [24,113184,430348,902208,3227782,5521457,8532035,13501080,15731992] (.N (.N .L [24,113184,430348,902208,3227782,5521457,8532035,13501088,15731968] .L) [24,113184,430348,902208,3227782,5521457,8532035,13501120,15731968] .L)) [24,113184,430348,902208,3227782,5521457,8532035,13501312,15731968] (.N (.N (.N .L [24,113184,430348,902208,3227782,5521457,8532035,13502080,15731968] .L) [24,113184,430348,902208,3227782,5521457,8532035,13503104,15731968] .L) [24,113184,430348,902208,3227782,5521457,8532039,13501056,15731968] (.N (.N .L [24,113184,430348,902208,3227782,5521457,8532043,13501056,15731968] .L) [24,113184,430348,902208,3227782,5521457,8532051,13501056,15731968] .L))) [24,113184,430348,902208,3227782,5521457,8532059,13501056,15731968] (.N (.N (.N (.N .L [24,113184,430348,902208,3227782,5521457,8532059,13501056,15731992] .L) [24,113184,430348,902208,3227782,5521457,8532059,13501080,15731968] (.N .L [24,113184,430348,902208,3227782,5521457,8532067,13501056,15731968] .L)) [24,113184,430348,902208,3227782,5521457,8532163,13501056,15731968] (.N (.N .L [24,113184,430348,902208,3227782,5521457,8532291,13501056,15731968] .L) [24,113184,430348,902208,3227782,5521457,8532547,13501056,15731968] .L)) [24,113184,430348,902208,3227782,5521457,8533059,13501056,15731968] (.N (.N (.N .L [24,113184,430348,902208,3227782,5521457,8534083,13501056,15731968] .L) [24,113184,430348,902208,3227782,5521459,8532035,13501056,15731968] .L) [24,113184,430348,902208,3227782,5521461,8532035,13501056,15731968] (.N (.N .L [24,113184,430348,902208,3227782,5521465,8532035,13501056,15731968] .L) [24,113184,430348,902208,3227782,5521465,8532035,13501056,15731992] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8aaaa_ok : Tree.all (expFast true T7 7) T8aaaa = true := by decide +kernel
def T8aaab : Tree := (.N (.N (.N (.N (.N (.N .L [24,113184,430348,902208,3227782,5521465,8532059,13501056,15731968] .L) [24,113184,430348,902208,3227782,5521521,8532035,13501056,15731968] (.N .L [24,113184,430348,902208,3227782,5521585,8532035,13501056,15731968] .L)) [24,113184,430348,902208,3227782,5521713,8532035,13501056,15731968] (.N (.N .L [24,113184,430348,902208,3227782,5521969,8532035,13501056,15731968] .L) [24,113184,430348,902208,3227782,5522481,8532035,13501056,15731968] .L)) [24,113184,430348,902208,3227782,5523505,8532035,13501056,15731968] (.N (.N (.N .L [24,113184,430348,902208,3227783,5521457,8532035,13501056,15731968] .L) [24,113184,430348,902208,3227790,5521457,8532035,13501056,15731968] .L) [24,113184,430348,902208,3227798,5521457,8532035,13501056,15731968] (.N (.N .L [24,113184,430348,902208,3227806,5521457,8532035,13501056,15731968] .L) [24,113184,430348,902208,3227806,5521457,8532035,13501056,15731992] .L))) [24,113184,430348,902208,3227806,5521457,8532035,13501080,15731968] (.N (.N (.N (.N .L [24,113184,430348,902208,3227806,5521457,8532059,13501056,15731968] .L) [24,113184,430348,902208,3227806,5521465,8532035,13501056,15731968] (.N .L [24,113184,430348,902208,3227814,5521457,8532035,13501056,15731968] .L)) [24,113184,430348,902208,3227846,5521457,8532035,13501056,15731968] (.N (.N .L [24,113184,430348,902208,3228038,5521457,8532035,13501056,15731968] .L) [24,113184,430348,902208,3228294,5521457,8532035,13501056,15731968] .L)) [24,113184,430348,902208,3228806,5521457,8532035,13501056,15731968] (.N (.N (.N .L [24,113184,430348,902208,3229830,5521457,8532035,13501056,15731968] .L) [24,113184,430348,902209,3227782,5521457,8532035,13501056,15731968] .L) [24,113184,430348,902210,3227782,5521457,8532035,13501056,15731968] (.N (.N .L [24,113184,430348,902212,3227782,5521457,8532035,13501056,15731968] .L) [24,113184,430348,902216,3227782,5521457,8532035,13501056,15731968] .L)))) [24,113184,430348,902224,3227782,5521457,8532035,13501056,15731968] (.N (.N (.N (.N (.N .L [24,113184,430348,902232,3227782,5521457,8532035,13501056,15731968] .L) [24,113184,430348,902232,3227782,5521457,8532035,13501056,15731992] (.N .L [24,113184,430348,902232,3227782,5521457,8532035,13501080,15731968] .L)) [24,113184,430348,902232,3227782,5521457,8532059,13501056,15731968] (.N (.N .L [24,113184,430348,902232,3227782,5521465,8532035,13501056,15731968] .L) [24,113184,430348,902232,3227806,5521457,8532035,13501056,15731968] .L)) [24,113184,430348,902240,3227782,5521457,8532035,13501056,15731968] (.N (.N (.N .L [24,113184,430348,902336,3227782,5521457,8532035,13501056,15731968] .L) [24,113184,430348,902464,3227782,5521457,8532035,13501056,15731968] .L) [24,113184,430348,902720,3227782,5521457,8532035,13501056,15731968] (.N (.N .L [24,113184,430348,904256,3227782,5521457,8532035,13501056,15731968] .L) [24,113184,430349,902208,3227782,5521457,8532035,13501056,15731968] .L))) [24,113184,430350,902208,3227782,5521457,8532035,13501056,15731968] (.N (.N (.N (.N .L [24,113184,430364,902208,3227782,5521457,8532035,13501056,15731968] .L) [24,113184,430364,902208,3227782,5521457,8532035,13501056,15731992] (.N .L [24,113184,430364,902208,3227782,5521457,8532035,13501080,15731968] .L)) [24,113184,430364,902208,3227782,5521457,8532059,13501056,15731968] (.N (.N .L [24,113184,430364,902208,3227782,5521465,8532035,13501056,15731968] .L) [24,113184,430364,902208,3227806,5521457,8532035,13501056,15731968] .L)) [24,113184,430364,902232,3227782,5521457,8532035,13501056,15731968] (.N (.N (.N .L [24,113184,430380,902208,3227782,5521457,8532035,13501056,15731968] .L) [24,113184,430412,902208,3227782,5521457,8532035,13501056,15731968] .L) [24,113184,430476,902208,3227782,5521457,8532035,13501056,15731968] (.N (.N .L [24,113184,430860,902208,3227782,5521457,8532035,13501056,15731968] .L) [24,113184,431372,902208,3227782,5521457,8532035,13501056,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8aaab_ok : Tree.all (expFast true T7 7) T8aaab = true := by decide +kernel
def T8aaa : Tree := .N T8aaaa [24,113184,430348,902208,3227782,5521465,8532035,13501080,15731968] T8aaab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8aaa_ok : Tree.all (expFast true T7 7) T8aaa = true :=
  Tree.all_node _ _ _ _ T8aaaa_ok (by decide +kernel) T8aaab_ok
def T8aaba : Tree := (.N (.N (.N (.N (.N (.N .L [24,113185,430348,902208,3227782,5521457,8532035,13501056,15731968] .L) [24,113186,430348,902208,3227782,5521457,8532035,13501056,15731968] (.N .L [24,113188,430348,902208,3227782,5521457,8532035,13501056,15731968] .L)) [24,113192,430348,902208,3227782,5521457,8532035,13501056,15731968] (.N (.N .L [24,113200,430348,902208,3227782,5521457,8532035,13501056,15731968] .L) [24,113208,430348,902208,3227782,5521457,8532035,13501056,15731968] .L)) [24,113208,430348,902208,3227782,5521457,8532035,13501056,15731992] (.N (.N (.N .L [24,113208,430348,902208,3227782,5521457,8532035,13501080,15731968] .L) [24,113208,430348,902208,3227782,5521457,8532059,13501056,15731968] .L) [24,113208,430348,902208,3227782,5521465,8532035,13501056,15731968] (.N (.N .L [24,113208,430348,902208,3227806,5521457,8532035,13501056,15731968] .L) [24,113208,430348,902232,3227782,5521457,8532035,13501056,15731968] .L))) [24,113208,430364,902208,3227782,5521457,8532035,13501056,15731968] (.N (.N (.N (.N .L [24,113248,430348,902208,3227782,5521457,8532035,13501056,15731968] .L) [24,113312,430348,902208,3227782,5521457,8532035,13501056,15731968] (.N .L [24,113440,430348,902208,3227782,5521457,8532035,13501056,15731968] .L)) [24,114208,430348,902208,3227782,5521457,8532035,13501056,15731968] (.N (.N .L [25,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .L) [26,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .L)) [28,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.N (.N (.N .L [49,113184,430348,902208,3227782,8532035,11083800,13501056,15731968] .L) [56,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .L) [64,113184,431372,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [64,114208,430348,3227782,5521457,8532035,11083800,13501056,15731968] .L) [67,113184,430348,902208,3227782,5521457,11083800,13501056,15731968] .L)))) [88,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.N (.N (.N (.N (.N .L [128,113184,430348,902208,3227782,5521457,8532035,11083800,15732480] .L) [128,113184,430348,902208,3227782,5521969,8532035,11083800,15731968] (.N .L [134,113184,430348,902208,5521457,8532035,11083800,13501056,15731968] .L)) [152,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.N (.N .L [268,113184,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [280,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .L)) [512,113184,430348,902208,3227782,5521457,8532163,11083800,15731968] (.N (.N (.N .L [512,113184,430476,902208,3227782,5521457,8532035,11083800,15731968] .L) [536,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .L) [640,113184,430348,902208,3227782,5521457,8532035,11083800,15731968] (.N (.N .L [640,113184,430348,902208,3227782,5521457,8532035,11083800,15732608] .L) [640,113184,430348,902208,3227782,5521457,8532035,11084440,15731968] .L))) [640,113184,430348,902208,3227782,5521457,8532675,11083800,15731968] (.N (.N (.N (.N .L [640,113184,430348,902208,3227782,5522097,8532035,11083800,15731968] .L) [640,113184,430348,902208,3228294,5521457,8532035,11083800,15731968] (.N .L [640,113184,430348,902848,3227782,5521457,8532035,11083800,15731968] .L)) [640,113184,430988,902208,3227782,5521457,8532035,11083800,15731968] (.N (.N .L [640,113312,430348,902208,3227782,5521457,8532035,11083800,15731968] .L) [1024,113184,430348,3227782,5521521,8532035,11083800,13501056,15731968] .L)) [1024,113184,430348,3227846,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [1048,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .L) [1088,113184,430348,3227782,5521457,8532035,11083800,13501056,15731968] .L) [1088,113184,430348,3227782,5521457,8532035,11083800,13501056,15732032] (.N (.N .L [1088,113184,430348,3227782,5521457,8532035,11083800,13502144,15731968] .L) [1088,113184,430348,3227782,5521457,8532035,11084888,13501056,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8aaba_ok : Tree.all (expFast true T7 7) T8aaba = true := by decide +kernel
def T8aabb : Tree := (.N (.N (.N (.N (.N (.N .L [1088,113184,430348,3227782,5522545,8532035,11083800,13501056,15731968] .L) [1088,113184,430348,3228870,5521457,8532035,11083800,13501056,15731968] (.N .L [1088,113184,431436,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [1088,114272,430348,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [2072,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .L) [2592,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [3328,113184,430348,902208,3227782,5521457,8532035,11083800,13501056] (.N (.N (.N .L [39456,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [73752,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .L) [73752,113208,430348,902208,3227782,5521457,8532035,13501056,15731968] (.N (.N .L [83008,113184,430348,3227782,5521457,8532035,11083800,13501056,15731968] .L) [99392,113184,430348,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [113184,113208,430348,902208,3227782,5521457,8532035,13501056,15731992] (.N (.N (.N (.N .L [113184,113208,430348,902208,3227782,5521457,8532035,13501080,15731968] .L) [113184,113208,430348,902208,3227782,5521465,8532035,13501056,15731968] (.N .L [113184,113208,430348,902208,3227806,5521457,8532035,13501056,15731968] .L)) [113184,135235,430348,902208,3227782,5521457,11083800,13501056,15731968] (.N (.N .L [113184,279616,430348,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,296000,430348,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,312384,430348,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,393856,430348,902208,3227782,5521457,8532035,11083800,15731968] .L) [113184,430348,430364,902208,3227782,5521457,8532035,13501056,15731992] .L) [113184,430348,430364,902208,3227806,5521457,8532035,13501056,15731968] (.N (.N .L [113184,430348,589848,902208,3227782,5521457,8532035,13501056,15731968] .L) [113184,430348,589848,902232,3227782,5521457,8532035,13501056,15731968] .L)))) [113184,430348,590912,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N (.N .L [113184,430348,598040,902208,3227782,5521457,8532035,13501056,15731968] .L) [113184,430348,787072,902208,3227782,5521457,8532035,11083800,15731968] (.N .L [113184,430348,787520,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,902232,3227782,5521457,8532035,13501056,15731992] (.N (.N .L [113184,430348,902208,902232,3227782,5521457,8532059,13501056,15731968] .L) [113184,430348,902208,1065094,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,2162712,3227782,5521457,8532035,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,2162712,3227806,5521457,8532035,13501056,15731968] .L) [113184,430348,902208,2170904,3227782,5521457,8532035,13501056,15731968] .L) [113184,430348,902208,2687000,3227782,5521457,8532035,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,3227806,5521457,8532035,13501080,15731968] .L) [113184,430348,902208,3227782,3227806,5521457,8532059,13501056,15731968] .L))) [113184,430348,902208,3227782,4457088,5521457,8532035,11083800,15731968] (.N (.N (.N (.N .L [113184,430348,902208,3227782,4588160,5521457,8532035,11083800,15731968] .L) [113184,430348,902208,3227782,5246208,5521457,8532035,11083800,13501056] (.N .L [113184,430348,902208,3227782,5521457,5521465,8532059,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,5689661,8532059,13501056,15731992] (.N (.N .L [113184,430348,902208,3227782,5521457,8396824,8532035,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8396824,8532059,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8462360,8532035,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8520320,8532035,11083800,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,8532059,13501056,15731992] .L) [113184,430348,902208,3227782,5521457,8532035,8912920,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,8912920,13501080,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,8913536,11083800,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8aabb_ok : Tree.all (expFast true T7 7) T8aabb = true := by decide +kernel
def T8aab : Tree := .N T8aaba [1088,113184,430348,3227782,5521457,8533059,11083800,13501056,15731968] T8aabb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8aab_ok : Tree.all (expFast true T7 7) T8aab = true :=
  Tree.all_node _ _ _ _ T8aaba_ok (by decide +kernel) T8aabb_ok
def T8aa : Tree := .N T8aaa [24,113184,432396,902208,3227782,5521457,8532035,13501056,15731968] T8aab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8aa_ok : Tree.all (expFast true T7 7) T8aa = true :=
  Tree.all_node _ _ _ _ T8aaa_ok (by decide +kernel) T8aab_ok
def T8abaa : Tree := (.N (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,8978456,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,8986648,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,10485784,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,10485784,13501056,15731992] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,10493976,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,10551320,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,10559512,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11010072,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11075608,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,12583552,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731969] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731970] .L))) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731971] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731972] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731974] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731980] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731984] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731985] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732000] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732001] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732016] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732033] .L)))) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732034] (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732096] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732098] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732100] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732512] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732608] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501057,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501057,15731969] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501058,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501058,15731970] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501059,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501060,15731968] .L))) [113184,430348,902208,3227782,5521457,8532035,11083800,13501060,15731972] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501062,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501064,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501064,15731976] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501068,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501072,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501072,15731984] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501073,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501080,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501080,15731992] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501088,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501088,15732000] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501089,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8abaa_ok : Tree.all (expFast true T7 7) T8abaa = true := by decide +kernel
def T8abab : Tree := (.N (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501120,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501120,15732032] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501121,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501122,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501312,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501316,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501320,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13502080,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13502144,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13502336,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13503104,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13503136,15731968] .L))) [113184,430348,902208,3227782,5521457,8532035,11083800,13503360,15731968] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13504128,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13513411,15732480] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13538188,15732480] .L)) [113184,430348,902208,3227782,5521457,8532035,11083801,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083801,13501056,15731969] .L) [113184,430348,902208,3227782,5521457,8532035,11083801,13501057,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11083802,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083802,13501056,15731970] .L) [113184,430348,902208,3227782,5521457,8532035,11083802,13501058,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083803,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083804,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083804,13501056,15731972] .L)))) [113184,430348,902208,3227782,5521457,8532035,11083804,13501060,15731968] (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083806,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083832,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083832,13501056,15732000] .L)) [113184,430348,902208,3227782,5521457,8532035,11083832,13501088,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083833,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083864,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11083864,13501056,15732032] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083864,13501120,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083865,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083866,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083928,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083928,13501056,15732096] .L))) [113184,430348,902208,3227782,5521457,8532035,11083928,14566065,15731968] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083930,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083932,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11084056,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11084056,13501312,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11084060,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11084312,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11084312,13501056,15732480] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11084312,13538188,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11084344,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11084440,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11084824,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11084824,13502080,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8abab_ok : Tree.all (expFast true T7 7) T8abab = true := by decide +kernel
def T8aba : Tree := .N T8abaa [113184,430348,902208,3227782,5521457,8532035,11083800,13501104,15731968] T8abab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8aba_ok : Tree.all (expFast true T7 7) T8aba = true :=
  Tree.all_node _ _ _ _ T8abaa_ok (by decide +kernel) T8abab_ok
def T8abba : Tree := (.N (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11085080,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11085848,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11085848,13503104,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11085880,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11086104,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11086360,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11086872,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11123256,13501056,15731976] .L) [113184,430348,902208,3227782,5521457,8532035,11123256,13501056,15731992] .L) [113184,430348,902208,3227782,5521457,8532035,11123256,13501064,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11123256,13501080,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11219035,13501056,15731976] .L))) [113184,430348,902208,3227782,5521457,8532035,11219035,13501056,15731992] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11396184,13501056,15731992] .L) [113184,430348,902208,3227782,5521457,8532035,11514140,13501056,15731992] (.N .L [113184,430348,902208,3227782,5521457,8532035,12148894,13501072,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,12148894,13501080,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532039,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532039,11083800,13501056,15731972] .L)) [113184,430348,902208,3227782,5521457,8532039,11083800,13501060,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532039,11083804,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532043,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532043,11083800,13501056,15731976] (.N (.N .L [113184,430348,902208,3227782,5521457,8532043,11083800,13501064,15731968] .L) [113184,430348,902208,3227782,5521457,8532047,11083800,13501056,15731968] .L)))) [113184,430348,902208,3227782,5521457,8532051,11083800,13501056,15731968] (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532051,11083800,13501056,15731984] .L) [113184,430348,902208,3227782,5521457,8532051,11083800,13501072,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532051,12148894,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8532051,13501056,15731968,16330008] (.N (.N .L [113184,430348,902208,3227782,5521457,8532059,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532059,11083800,13501056,15731992] .L)) [113184,430348,902208,3227782,5521457,8532059,11083800,13501080,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532059,11396184,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532059,12148894,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532059,13501056,15731968,15731992] (.N (.N .L [113184,430348,902208,3227782,5521457,8532059,13501056,15731968,16330008] .L) [113184,430348,902208,3227782,5521457,8532059,13501056,15731968,16605241] .L))) [113184,430348,902208,3227782,5521457,8532059,13501056,15731992] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532067,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532067,11083800,13501056,15732000] (.N .L [113184,430348,902208,3227782,5521457,8532067,11083800,13501088,15731968] .L)) [113184,430348,902208,3227782,5521457,8532067,11083832,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532083,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532163,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8532163,11083800,13501056,15732096] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532163,11083800,14566065,15731968] .L) [113184,430348,902208,3227782,5521457,8532163,11083800,15731968,16650112] .L) [113184,430348,902208,3227782,5521457,8532163,11083928,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532167,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532291,11083800,13501056,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8abba_ok : Tree.all (expFast true T7 7) T8abba = true := by decide +kernel
def T8abbb : Tree := (.N (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532291,11084056,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532295,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532299,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8532547,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532547,11083800,13501056,15732480] .L) [113184,430348,902208,3227782,5521457,8532547,11084312,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8532579,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532675,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8533059,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8533059,11083800,13502080,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8533059,11084824,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8533315,11083800,13501056,15731968] .L))) [113184,430348,902208,3227782,5521457,8534083,11083800,13501056,15731968] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8534083,11083800,13503104,15731968] .L) [113184,430348,902208,3227782,5521457,8534083,11085848,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8534115,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8534339,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8534595,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8535107,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5521459,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521459,8532035,11083800,13501056,15731970] .L) [113184,430348,902208,3227782,5521459,8532035,11083800,13501058,15731968] .L) [113184,430348,902208,3227782,5521459,8532035,11083802,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521461,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521461,8532035,11083800,13501056,15731972] .L)))) [113184,430348,902208,3227782,5521461,8532035,11083800,13501060,15731968] (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521461,8532035,11083804,13501056,15731968] .L) [113184,430348,902208,3227782,5521461,8532039,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521463,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5521465,5689661,8532059,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521465,8532035,8532059,13501056,15731968] .L) [113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731976] (.N (.N (.N .L [113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731992] .L) [113184,430348,902208,3227782,5521465,8532035,11083800,13501064,15731968] .L) [113184,430348,902208,3227782,5521465,8532035,11083800,13501080,15731968] (.N (.N .L [113184,430348,902208,3227782,5521465,8532035,11123256,13501056,15731968] .L) [113184,430348,902208,3227782,5521465,8532035,11219035,13501056,15731968] .L))) [113184,430348,902208,3227782,5521465,8532043,11083800,13501056,15731968] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521465,8532059,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521465,8532059,13501056,15731968] .L) [113184,430348,902208,3227782,5521469,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15732032] .L)) [113184,430348,902208,3227782,5521521,8532035,11083800,13501120,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521521,8532035,11083864,13501056,15731968] .L) [113184,430348,902208,3227782,5521523,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521585,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521585,8532035,11083800,13501056,15732096] .L) [113184,430348,902208,3227782,5521585,8532035,11083928,13501056,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8abbb_ok : Tree.all (expFast true T7 7) T8abbb = true := by decide +kernel
def T8abb : Tree := .N T8abba [113184,430348,902208,3227782,5521457,8532291,11083800,13501312,15731968] T8abbb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8abb_ok : Tree.all (expFast true T7 7) T8abb = true :=
  Tree.all_node _ _ _ _ T8abba_ok (by decide +kernel) T8abbb_ok
def T8ab : Tree := .N T8aba [113184,430348,902208,3227782,5521457,8532035,11084888,13501056,15731968] T8abb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8ab_ok : Tree.all (expFast true T7 7) T8ab = true :=
  Tree.all_node _ _ _ _ T8aba_ok (by decide +kernel) T8abb_ok
def T8a : Tree := .N T8aa [113184,430348,902208,3227782,5521457,8532035,8921112,13501056,15731968] T8ab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8a_ok : Tree.all (expFast true T7 7) T8a = true :=
  Tree.all_node _ _ _ _ T8aa_ok (by decide +kernel) T8ab_ok
def T8baaa : Tree := (.N (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521587,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521589,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521713,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5521713,8532035,11083800,13501312,15731968] (.N (.N .L [113184,430348,902208,3227782,5521713,8532035,11084056,13501056,15731968] .L) [113184,430348,902208,3227782,5521713,8532291,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5521717,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521721,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521969,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521969,8532035,11083800,13501056,15732480] (.N (.N .L [113184,430348,902208,3227782,5521969,8532035,11083800,13513411,15731968] .L) [113184,430348,902208,3227782,5521969,8532035,11083800,13538188,15731968] .L))) [113184,430348,902208,3227782,5521969,8532035,11084312,13501056,15731968] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521969,8532547,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5522097,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5522481,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5522481,8532035,11083800,13502080,15731968] (.N (.N .L [113184,430348,902208,3227782,5522481,8532035,11084824,13501056,15731968] .L) [113184,430348,902208,3227782,5522481,8533059,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5522545,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5522737,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5523505,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5523505,8532035,11083800,13503104,15731968] (.N (.N .L [113184,430348,902208,3227782,5523505,8532035,11085848,13501056,15731968] .L) [113184,430348,902208,3227782,5523505,8534083,11083800,13501056,15731968] .L)))) [113184,430348,902208,3227782,5523761,8532035,11083800,13501056,15731968] (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5524017,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5524529,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15732001] .L)) [113184,430348,902208,3227782,5689661,8532035,11083833,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5689661,8532059,13501056,15731968,16605241] .L) [113184,430348,902208,3227783,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3227783,5521457,8532035,11083800,13501056,15731969] (.N (.N (.N .L [113184,430348,902208,3227783,5521457,8532035,11083800,13501057,15731968] .L) [113184,430348,902208,3227783,5521457,8532035,11083801,13501056,15731968] .L) [113184,430348,902208,3227790,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227790,5521457,8532035,11083800,13501056,15731976] .L) [113184,430348,902208,3227790,5521457,8532035,11083800,13501064,15731968] .L))) [113184,430348,902208,3227790,5521457,8532035,11123256,13501056,15731968] (.N (.N (.N (.N .L [113184,430348,902208,3227790,5521457,8532035,11219035,13501056,15731968] .L) [113184,430348,902208,3227790,5521457,8532043,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227790,5521465,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3227798,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227798,5521457,8532035,11083800,13501056,15731984] .L) [113184,430348,902208,3227798,5521457,8532035,11083800,13501072,15731968] .L)) [113184,430348,902208,3227798,5521457,8532051,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227799,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227806,5521457,5689661,8532035,13501080,15731968] .L) [113184,430348,902208,3227806,5521457,5689661,8532059,13501056,15731968] (.N (.N .L [113184,430348,902208,3227806,5521457,8532035,8532059,13501056,15731968] .L) [113184,430348,902208,3227806,5521457,8532035,11083800,13501056,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8baaa_ok : Tree.all (expFast true T7 7) T8baaa = true := by decide +kernel
def T8baab : Tree := (.N (.N (.N (.N (.N (.N .L [113184,430348,902208,3227806,5521457,8532035,11083800,13501080,15731968] .L) [113184,430348,902208,3227806,5521457,8532035,11123256,13501056,15731968] (.N .L [113184,430348,902208,3227806,5521457,8532035,11219035,13501056,15731968] .L)) [113184,430348,902208,3227806,5521457,8532035,11514140,13501056,15731968] (.N (.N .L [113184,430348,902208,3227806,5521457,8532035,13501056,13501080,15731968] .L) [113184,430348,902208,3227806,5521457,8532035,13501056,15671960,15731968] .L)) [113184,430348,902208,3227806,5521457,8532035,13501080,15731968] (.N (.N (.N .L [113184,430348,902208,3227806,5521457,8532059,11083800,13501056,15731968] .L) [113184,430348,902208,3227806,5521457,8532059,13501056,15731968] .L) [113184,430348,902208,3227806,5521465,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227814,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227814,5521457,8532035,11083800,13501056,15732000] .L))) [113184,430348,902208,3227814,5521457,8532035,11083800,13501088,15731968] (.N (.N (.N (.N .L [113184,430348,902208,3227814,5521457,8532035,11083832,13501056,15731968] .L) [113184,430348,902208,3227814,5521457,8532067,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227815,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3227815,5689661,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227830,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227846,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3227846,5521457,8532035,11083800,13501056,15732032] (.N (.N (.N .L [113184,430348,902208,3227846,5521457,8532035,11083800,13501120,15731968] .L) [113184,430348,902208,3227846,5521457,8532035,11083864,13501056,15731968] .L) [113184,430348,902208,3227846,5521521,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227847,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3228038,5521457,8532035,11083800,13501056,15731968] .L)))) [113184,430348,902208,3228038,5521457,8532035,11083800,13501312,15731968] (.N (.N (.N (.N (.N .L [113184,430348,902208,3228038,5521457,8532035,11084056,13501056,15731968] .L) [113184,430348,902208,3228038,5521457,8532291,11083800,13501056,15731968] (.N .L [113184,430348,902208,3228038,5521713,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3228046,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3228294,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3228294,5521457,8532035,11083800,13501056,15732480] .L)) [113184,430348,902208,3228294,5521457,8532035,11083800,13513411,15731968] (.N (.N (.N .L [113184,430348,902208,3228294,5521457,8532035,11083800,13538188,15731968] .L) [113184,430348,902208,3228294,5521457,8532035,11084312,13501056,15731968] .L) [113184,430348,902208,3228294,5521457,8532547,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3228294,5521969,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3228326,5521457,8532035,11083800,13501056,15731968] .L))) [113184,430348,902208,3228806,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [113184,430348,902208,3228806,5521457,8532035,11083800,13502080,15731968] .L) [113184,430348,902208,3228806,5521457,8532035,11084824,13501056,15731968] (.N .L [113184,430348,902208,3228806,5521457,8533059,11083800,13501056,15731968] .L)) [113184,430348,902208,3228806,5522481,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3228870,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3229062,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3229830,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3229830,5521457,8532035,11083800,13503104,15731968] .L) [113184,430348,902208,3229830,5521457,8532035,11085848,13501056,15731968] .L) [113184,430348,902208,3229830,5521457,8534083,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3229830,5523505,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3229862,5521457,8532035,11083800,13501056,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8baab_ok : Tree.all (expFast true T7 7) T8baab = true := by decide +kernel
def T8baa : Tree := .N T8baaa [113184,430348,902208,3227806,5521457,8532035,11083800,13501056,15731992] T8baab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8baa_ok : Tree.all (expFast true T7 7) T8baa = true :=
  Tree.all_node _ _ _ _ T8baaa_ok (by decide +kernel) T8baab_ok
def T8baba : Tree := (.N (.N (.N (.N (.N (.N .L [113184,430348,902208,3230342,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3230854,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902209,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902209,3227782,5521457,8532035,11083800,13501056,15731969] (.N (.N .L [113184,430348,902209,3227782,5521457,8532035,11083800,13501057,15731968] .L) [113184,430348,902209,3227782,5521457,8532035,11083801,13501056,15731968] .L)) [113184,430348,902209,3227783,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902210,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902210,3227782,5521457,8532035,11083800,13501056,15731970] .L) [113184,430348,902210,3227782,5521457,8532035,11083800,13501058,15731968] (.N (.N .L [113184,430348,902210,3227782,5521457,8532035,11083802,13501056,15731968] .L) [113184,430348,902210,3227782,5521459,8532035,11083800,13501056,15731968] .L))) [113184,430348,902211,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [113184,430348,902212,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902212,3227782,5521457,8532035,11083800,13501056,15731972] (.N .L [113184,430348,902212,3227782,5521457,8532035,11083800,13501060,15731968] .L)) [113184,430348,902212,3227782,5521457,8532035,11083804,13501056,15731968] (.N (.N .L [113184,430348,902212,3227782,5521457,8532039,11083800,13501056,15731968] .L) [113184,430348,902212,3227782,5521461,8532035,11083800,13501056,15731968] .L)) [113184,430348,902214,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902216,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902216,3227782,5521457,8532035,11083800,13501056,15731976] .L) [113184,430348,902216,3227782,5521457,8532035,11083800,13501064,15731968] (.N (.N .L [113184,430348,902216,3227782,5521457,8532035,11219035,13501056,15731968] .L) [113184,430348,902216,3227782,5521457,8532043,11083800,13501056,15731968] .L)))) [113184,430348,902216,3227782,5521465,8532035,11083800,13501056,15731968] (.N (.N (.N (.N (.N .L [113184,430348,902216,3227790,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902220,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902224,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902224,3227782,5521457,8532035,11083800,13501056,15731984] (.N (.N .L [113184,430348,902224,3227782,5521457,8532035,11083800,13501072,15731968] .L) [113184,430348,902224,3227782,5521457,8532035,13501056,15731968,16330008] .L)) [113184,430348,902224,3227782,5521457,8532051,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902224,3227798,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902225,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902232,3227782,5521457,5689661,8532035,13501056,15731992] (.N (.N .L [113184,430348,902232,3227782,5521457,5689661,8532059,13501056,15731968] .L) [113184,430348,902232,3227782,5521457,8532035,8532059,13501056,15731968] .L))) [113184,430348,902232,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [113184,430348,902232,3227782,5521457,8532035,11083800,13501056,15731992] .L) [113184,430348,902232,3227782,5521457,8532035,11083800,13501080,15731968] (.N .L [113184,430348,902232,3227782,5521457,8532035,11219035,13501056,15731968] .L)) [113184,430348,902232,3227782,5521457,8532035,13501056,15731968,15731992] (.N (.N .L [113184,430348,902232,3227782,5521457,8532035,13501056,15731968,16330008] .L) [113184,430348,902232,3227782,5521457,8532035,13501056,15731992] .L)) [113184,430348,902232,3227782,5521457,8532059,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902232,3227782,5521457,8532059,13501056,15731968] .L) [113184,430348,902232,3227782,5521465,8532035,11083800,13501056,15731968] .L) [113184,430348,902232,3227806,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902240,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902240,3227782,5521457,8532035,11083800,13501056,15732000] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8baba_ok : Tree.all (expFast true T7 7) T8baba = true := by decide +kernel
def T8babb : Tree := (.N (.N (.N (.N (.N (.N .L [113184,430348,902240,3227782,5521457,8532035,11083832,13501056,15731968] .L) [113184,430348,902240,3227782,5521457,8532067,11083800,13501056,15731968] (.N .L [113184,430348,902240,3227814,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902241,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902256,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902336,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902336,3227782,5521457,8532035,11083800,13501056,15732096] (.N (.N (.N .L [113184,430348,902336,3227782,5521457,8532035,11083800,15731968,16650112] .L) [113184,430348,902336,3227782,5521457,8532035,11083928,13501056,15731968] .L) [113184,430348,902336,3227782,5521457,8532163,11083800,13501056,15731968] (.N (.N .L [113184,430348,902336,3227782,5521585,8532035,11083800,13501056,15731968] .L) [113184,430348,902338,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [113184,430348,902340,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [113184,430348,902464,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902464,3227782,5521457,8532035,11083800,13501312,15731968] (.N .L [113184,430348,902464,3227782,5521457,8532035,11084056,13501056,15731968] .L)) [113184,430348,902464,3227782,5521457,8532291,11083800,13501056,15731968] (.N (.N .L [113184,430348,902464,3227782,5521713,8532035,11083800,13501056,15731968] .L) [113184,430348,902464,3228038,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902468,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902472,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902720,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902720,3227782,5521457,8532035,11083800,13501056,15732480] (.N (.N .L [113184,430348,902720,3227782,5521457,8532035,11083800,13513411,15731968] .L) [113184,430348,902720,3227782,5521457,8532035,11084312,13501056,15731968] .L)))) [113184,430348,902720,3227782,5521457,8532547,11083800,13501056,15731968] (.N (.N (.N (.N (.N .L [113184,430348,902720,3227782,5521969,8532035,11083800,13501056,15731968] .L) [113184,430348,902720,3228294,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902752,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902848,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,904256,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,904256,3227782,5521457,8532035,11083800,13503104,15731968] .L)) [113184,430348,904256,3227782,5521457,8532035,11085848,13501056,15731968] (.N (.N (.N .L [113184,430348,904256,3227782,5521457,8534083,11083800,13501056,15731968] .L) [113184,430348,904256,3227782,5523505,8532035,11083800,13501056,15731968] .L) [113184,430348,904256,3229830,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,904288,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,904512,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [113184,430348,904768,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [113184,430348,917088,3227782,5521457,8532035,11083800,13501056,15732032] .L) [113184,430348,917088,3227782,5521457,8532035,11083800,13501120,15731968] (.N .L [113184,430348,917088,3227782,5521521,8532035,11083800,13501056,15731968] .L)) [113184,430348,917088,3227846,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,1037644,3227782,5521457,8532035,11083800,13501056,15732032] .L) [113184,430348,1037644,3227782,5521457,8532035,11083864,13501056,15731968] .L)) [113184,430348,1037644,3227782,5521521,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,1037644,3227846,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,3227782,4048070,5521457,8532035,11083800,13502080,15731968] .L) [113184,430348,3227782,4048070,5521457,8533059,11083800,13501056,15731968] (.N (.N .L [113184,430348,3227782,5521457,6145137,8532035,11084824,13501056,15731968] .L) [113184,430348,3227782,5521457,6145137,8533059,11083800,13501056,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8babb_ok : Tree.all (expFast true T7 7) T8babb = true := by decide +kernel
def T8bab : Tree := .N T8baba [113184,430348,902240,3227782,5521457,8532035,11083800,13501088,15731968] T8babb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8bab_ok : Tree.all (expFast true T7 7) T8bab = true :=
  Tree.all_node _ _ _ _ T8baba_ok (by decide +kernel) T8babb_ok
def T8ba : Tree := .N T8baa [113184,430348,902208,3230086,5521457,8532035,11083800,13501056,15731968] T8bab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8ba_ok : Tree.all (expFast true T7 7) T8ba = true :=
  Tree.all_node _ _ _ _ T8baa_ok (by decide +kernel) T8bab_ok
def T8bbaa : Tree := (.N (.N (.N (.N (.N (.N .L [113184,430349,902208,3227782,5521457,8532035,11083800,13501056,15731969] .L) [113184,430349,902208,3227782,5521457,8532035,11083800,13501057,15731968] (.N .L [113184,430349,902208,3227782,5521457,8532035,11083801,13501056,15731968] .L)) [113184,430349,902208,3227783,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430349,902209,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430350,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430350,902208,3227782,5521457,8532035,11083800,13501056,15731970] (.N (.N (.N .L [113184,430350,902208,3227782,5521457,8532035,11083800,13501058,15731968] .L) [113184,430350,902208,3227782,5521457,8532035,11083802,13501056,15731968] .L) [113184,430350,902208,3227782,5521459,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430350,902210,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430351,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [113184,430364,902208,3227782,3227806,5521457,8532035,13501056,15731968] (.N (.N (.N (.N .L [113184,430364,902208,3227782,5521457,5689661,8532035,13501056,15731992] .L) [113184,430364,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430364,902208,3227782,5521457,8532035,11083800,13501056,15731984] .L)) [113184,430364,902208,3227782,5521457,8532035,11083800,13501056,15731992] (.N (.N .L [113184,430364,902208,3227782,5521457,8532035,11083800,13501072,15731968] .L) [113184,430364,902208,3227782,5521457,8532035,11083800,13501080,15731968] .L)) [113184,430364,902208,3227782,5521457,8532035,12148894,13501056,15731968] (.N (.N (.N .L [113184,430364,902208,3227782,5521457,8532035,13501056,15731968,15731992] .L) [113184,430364,902208,3227782,5521457,8532035,13501056,15731968,16330008] .L) [113184,430364,902208,3227782,5521457,8532035,13501056,15731992] (.N (.N .L [113184,430364,902208,3227782,5521457,8532051,11083800,13501056,15731968] .L) [113184,430364,902208,3227782,5521457,8532059,11083800,13501056,15731968] .L)))) [113184,430364,902208,3227782,5521465,8532035,11083800,13501056,15731968] (.N (.N (.N (.N (.N .L [113184,430364,902208,3227798,5521457,8532035,11083800,13501056,15731968] .L) [113184,430364,902208,3227806,5521457,5689661,8532035,13501056,15731968] (.N .L [113184,430364,902208,3227806,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430364,902208,3227806,5521457,8532035,13501056,15731968] (.N (.N .L [113184,430364,902224,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430364,902232,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430365,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430380,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430380,902208,3227782,5521457,8532035,11083800,13501056,15732000] .L) [113184,430380,902208,3227782,5521457,8532035,11083800,13501088,15731968] (.N (.N .L [113184,430380,902208,3227782,5521457,8532035,11083832,13501056,15731968] .L) [113184,430380,902208,3227782,5521457,8532067,11083800,13501056,15731968] .L))) [113184,430380,902208,3227814,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [113184,430380,902240,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430381,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430396,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430412,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430412,902208,3227782,5521457,8532035,11083800,13501056,15732032] .L) [113184,430412,902208,3227782,5521457,8532035,11083800,13501120,15731968] .L)) [113184,430412,902208,3227782,5521457,8532035,11083864,13501056,15731968] (.N (.N (.N .L [113184,430412,902208,3227782,5521521,8532035,11083800,13501056,15731968] .L) [113184,430412,902208,3227846,5521457,8532035,11083800,13501056,15731968] .L) [113184,430413,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430414,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430476,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8bbaa_ok : Tree.all (expFast true T7 7) T8bbaa = true := by decide +kernel
def T8bbab : Tree := (.N (.N (.N (.N (.N (.N .L [113184,430476,902208,3227782,5521457,8532035,11083800,14566065,15731968] .L) [113184,430476,902208,3227782,5521457,8532035,11083800,15731968,16650112] (.N .L [113184,430476,902208,3227782,5521457,8532035,11083928,13501056,15731968] .L)) [113184,430476,902208,3227782,5521457,8532163,11083800,13501056,15731968] (.N (.N .L [113184,430476,902208,3227782,5521585,8532035,11083800,13501056,15731968] .L) [113184,430476,902336,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430478,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430860,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430860,902208,3227782,5521457,8532035,11083800,13501056,15732480] .L) [113184,430860,902208,3227782,5521457,8532035,11084312,13501056,15731968] (.N (.N .L [113184,430860,902208,3227782,5521457,8532547,11083800,13501056,15731968] .L) [113184,430860,902208,3227782,5521969,8532035,11083800,13501056,15731968] .L))) [113184,430860,902208,3228294,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [113184,430860,902720,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430892,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430988,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,431372,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,431372,902208,3227782,5521457,8532035,11083800,13502080,15731968] .L) [113184,431372,902208,3227782,5521457,8532035,11084824,13501056,15731968] .L)) [113184,431372,902208,3227782,5521457,8533059,11083800,13501056,15731968] (.N (.N (.N .L [113184,431372,902208,3227782,5522481,8532035,11083800,13501056,15731968] .L) [113184,431372,902208,3228806,5521457,8532035,11083800,13501056,15731968] .L) [113184,431372,3227782,4048070,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,431372,3227782,5521457,6145137,8532035,11083800,13501056,15731968] .L) [113184,431436,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)))) [113184,432396,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N (.N .L [113184,432396,902208,3227782,5521457,8532035,11083800,13503104,15731968] .L) [113184,432396,902208,3227782,5521457,8532035,11085848,13501056,15731968] (.N .L [113184,432396,902208,3227782,5521457,8534083,11083800,13501056,15731968] .L)) [113184,432396,902208,3227782,5523505,8532035,11083800,13501056,15731968] (.N (.N .L [113184,432396,902208,3229830,5521457,8532035,11083800,13501056,15731968] .L) [113184,432396,904256,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,432428,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,432908,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,433420,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,902208,3227782,5521457,5689661,8532035,11084060,13501056,15731968] (.N (.N .L [113184,902208,3227782,5521457,5689661,8532035,11514140,13501056,15731992] .L) [113184,902208,3227782,5521457,5689661,8532295,11083800,13501056,15731968] .L))) [113184,902208,3227782,5689661,8532035,11514140,13501056,16010545,16330008] (.N (.N (.N (.N .L [113184,902208,3227782,5689661,8827215,11083800,13501056,15875395,16010545] .L) [113184,902208,3227782,5689661,8827215,11219035,13501056,15731968,16605241] (.N .L [113184,902208,3227806,5521457,5689661,8532035,11514140,13501056,15731968] .L)) [113184,902208,5689661,7684279,8532035,11514140,12148894,13501056,15731968] (.N (.N .L [113184,902208,5689661,7684279,8827215,11083800,11759815,13501056,15731968] .L) [113185,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113185,430348,902208,3227782,5521457,8532035,11083800,13501056,15731969] (.N (.N (.N .L [113185,430348,902208,3227782,5521457,8532035,11083800,13501057,15731968] .L) [113185,430348,902208,3227782,5521457,8532035,11083801,13501056,15731968] .L) [113185,430348,902208,3227783,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113185,430348,902209,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113185,430349,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8bbab_ok : Tree.all (expFast true T7 7) T8bbab = true := by decide +kernel
def T8bba : Tree := .N T8bbaa [113184,430476,902208,3227782,5521457,8532035,11083800,13501056,15732096] T8bbab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8bba_ok : Tree.all (expFast true T7 7) T8bba = true :=
  Tree.all_node _ _ _ _ T8bbaa_ok (by decide +kernel) T8bbab_ok
def T8bbba : Tree := (.N (.N (.N (.N (.N (.N .L [113186,430348,902208,3227782,5521457,8532035,11083800,13501056,15731970] .L) [113186,430348,902208,3227782,5521457,8532035,11083800,13501058,15731968] (.N .L [113186,430348,902208,3227782,5521457,8532035,11083802,13501056,15731968] .L)) [113186,430348,902208,3227782,5521459,8532035,11083800,13501056,15731968] (.N (.N .L [113186,430348,902210,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113186,430350,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113187,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113188,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113188,430348,902208,3227782,5521457,8532035,11083800,13501056,15731972] .L) [113188,430348,902208,3227782,5521457,8532035,11083800,13501060,15731968] (.N (.N .L [113188,430348,902208,3227782,5521457,8532035,11083804,13501056,15731968] .L) [113188,430348,902208,3227782,5521457,8532039,11083800,13501056,15731968] .L))) [113188,430348,902208,3227782,5521461,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [113188,430348,902212,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113190,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113192,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113192,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976] (.N (.N .L [113192,430348,902208,3227782,5521457,8532035,11083800,13501064,15731968] .L) [113192,430348,902208,3227782,5521457,8532043,11083800,13501056,15731968] .L)) [113192,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113192,430348,902208,3227790,5521457,8532035,11083800,13501056,15731968] .L) [113192,430348,902216,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113196,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113200,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113200,430348,902208,3227782,5521457,8532035,11083800,13501056,15731984] .L)))) [113200,430348,902208,3227782,5521457,8532035,11083800,13501072,15731968] (.N (.N (.N (.N (.N .L [113200,430348,902208,3227782,5521457,8532035,12148894,13501056,15731968] .L) [113200,430348,902208,3227782,5521457,8532035,13501056,15731968,16330008] (.N .L [113200,430348,902208,3227782,5521457,8532051,11083800,13501056,15731968] .L)) [113200,430348,902208,3227798,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113200,430348,902224,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113200,430364,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113201,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113208,430348,902208,3227782,3227806,5521457,8532035,13501056,15731968] .L) [113208,430348,902208,3227782,5521457,5521465,8532035,13501056,15731968] .L) [113208,430348,902208,3227782,5521457,5689661,8532035,13501056,15731992] (.N (.N .L [113208,430348,902208,3227782,5521457,5689661,8532035,13501080,15731968] .L) [113208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [113208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992] (.N (.N (.N (.N .L [113208,430348,902208,3227782,5521457,8532035,11083800,13501080,15731968] .L) [113208,430348,902208,3227782,5521457,8532035,12148894,13501056,15731968] (.N .L [113208,430348,902208,3227782,5521457,8532035,13501056,13501080,15731968] .L)) [113208,430348,902208,3227782,5521457,8532035,13501056,15671960,15731968] (.N (.N .L [113208,430348,902208,3227782,5521457,8532035,13501056,15731968,15731992] .L) [113208,430348,902208,3227782,5521457,8532035,13501056,15731968,16330008] .L)) [113208,430348,902208,3227782,5521457,8532035,13501056,15731968,16605241] (.N (.N (.N .L [113208,430348,902208,3227782,5521457,8532035,13501056,15731992] .L) [113208,430348,902208,3227782,5521457,8532035,13501080,15731968] .L) [113208,430348,902208,3227782,5521457,8532059,11083800,13501056,15731968] (.N (.N .L [113208,430348,902208,3227782,5521465,5689661,8532035,13501056,15731968] .L) [113208,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8bbba_ok : Tree.all (expFast true T7 7) T8bbba = true := by decide +kernel
def T8bbbb : Tree := (.N (.N (.N (.N (.N (.N .L [113208,430348,902208,3227782,5689661,8532035,13501056,15731968,16605241] .L) [113208,430348,902208,3227806,5521457,5689661,8532035,13501056,15731968] (.N .L [113208,430348,902208,3227806,5521457,8532035,11083800,13501056,15731968] .L)) [113208,430348,902208,3227806,5521457,8532035,13501056,15731968] (.N (.N .L [113208,430348,902232,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113208,430364,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113248,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113248,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032] .L) [113248,430348,902208,3227782,5521457,8532035,11083800,13501120,15731968] .L) [113248,430348,902208,3227782,5521457,8532035,11083864,13501056,15731968] (.N (.N .L [113248,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968] .L) [113248,430348,902208,3227846,5521457,8532035,11083800,13501056,15731968] .L))) [113248,430412,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [113249,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113250,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113312,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113312,430348,902208,3227782,5521457,8532035,11083800,13501056,15732096] (.N (.N .L [113312,430348,902208,3227782,5521457,8532035,11083800,14566065,15731968] .L) [113312,430348,902208,3227782,5521457,8532035,11083800,15731968,16650112] .L)) [113312,430348,902208,3227782,5521457,8532035,11083928,13501056,15731968] (.N (.N (.N .L [113312,430348,902208,3227782,5521457,8532163,11083800,13501056,15731968] .L) [113312,430348,902208,3227782,5521585,8532035,11083800,13501056,15731968] .L) [113312,430348,902336,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113312,430476,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113314,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)))) [113316,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N (.N .L [113440,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113440,430348,902208,3227782,5521457,8532035,11083800,13501312,15731968] (.N .L [113440,430348,902208,3227782,5521457,8532035,11084056,13501056,15731968] .L)) [113440,430348,902208,3227782,5521457,8532291,11083800,13501056,15731968] (.N (.N .L [113440,430348,902208,3227782,5521713,8532035,11083800,13501056,15731968] .L) [113440,430348,902208,3228038,5521457,8532035,11083800,13501056,15731968] .L)) [113440,430348,902464,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113444,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113444,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L) [113448,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [114208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [114208,430348,902208,3227782,5521457,8532035,11083800,13502080,15731968] .L))) [114208,430348,902208,3227782,5521457,8532035,11084824,13501056,15731968] (.N (.N (.N (.N .L [114208,430348,902208,3227782,5521457,8533059,11083800,13501056,15731968] .L) [114208,430348,902208,3227782,5522481,8532035,11083800,13501056,15731968] .L) [114208,430348,902208,3228806,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [114208,430348,3227782,4048070,5521457,8532035,11083800,13501056,15731968] .L) [114208,430348,3227782,5521457,6145137,8532035,11083800,13501056,15731968] .L)) [114208,431372,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [114272,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [114464,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [506668,902208,3227782,5689661,8532035,11083800,13501056,15843104,16010545] (.N (.N .L [506668,902208,3227782,5689661,8532035,11123256,13501056,15731968,16605241] .L) [506668,902208,3275430,5689661,7684279,8532035,11083800,13501056,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8bbbb_ok : Tree.all (expFast true T7 7) T8bbbb = true := by decide +kernel
def T8bbb : Tree := .N T8bbba [113208,430348,902208,3227782,5521465,8532035,13501056,15731968] T8bbbb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8bbb_ok : Tree.all (expFast true T7 7) T8bbb = true :=
  Tree.all_node _ _ _ _ T8bbba_ok (by decide +kernel) T8bbbb_ok
def T8bb : Tree := .N T8bba [113186,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] T8bbb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8bb_ok : Tree.all (expFast true T7 7) T8bb = true :=
  Tree.all_node _ _ _ _ T8bba_ok (by decide +kernel) T8bbb_ok
def T8b : Tree := .N T8ba [113184,430349,902208,3227782,5521457,8532035,11083800,13501056,15731968] T8bb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8b_ok : Tree.all (expFast true T7 7) T8b = true :=
  Tree.all_node _ _ _ _ T8ba_ok (by decide +kernel) T8bb_ok
def T8 : Tree := .N T8a [113184,430348,902208,3227782,5521585,8532163,11083800,13501056,15731968] T8b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T8_ok : Tree.all (expFast true T7 7) T8 = true :=
  Tree.all_node _ _ _ _ T8a_ok (by decide +kernel) T8b_ok
def T9aaaa : Tree := (.N (.N (.N (.N (.N (.N .L [1,24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .L) [1,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [1,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731969] .L)) [1,113184,430348,902208,3227782,5521457,8532035,11083800,13501057,15731968] (.N (.N .L [1,113184,430348,902208,3227782,5521457,8532035,11083801,13501056,15731968] .L) [1,113184,430348,902208,3227783,5521457,8532035,11083800,13501056,15731968] (.N .L [1,113184,430348,902209,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [1,113184,430349,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [1,113185,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [2,24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.N .L [2,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731970] .L)) [2,113184,430348,902208,3227782,5521457,8532035,11083800,13501058,15731968] (.N (.N .L [2,113184,430348,902208,3227782,5521457,8532035,11083802,13501056,15731968] .L) [2,113184,430348,902208,3227782,5521459,8532035,11083800,13501056,15731968] .L))) [2,113184,430348,902210,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [2,113184,430350,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [2,113186,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [3,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [4,24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.N (.N .L [4,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [4,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731972] (.N .L [4,113184,430348,902208,3227782,5521457,8532035,11083800,13501060,15731968] .L))) [4,113184,430348,902208,3227782,5521457,8532035,11083804,13501056,15731968] (.N (.N (.N .L [4,113184,430348,902208,3227782,5521457,8532039,11083800,13501056,15731968] .L) [4,113184,430348,902208,3227782,5521461,8532035,11083800,13501056,15731968] (.N .L [4,113184,430348,902212,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [4,113188,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [6,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [8,16,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .L)))) [8,24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.N (.N (.N (.N (.N .L [8,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976] .L) [8,113184,430348,902208,3227782,5521457,8532035,11083800,13501064,15731968] (.N .L [8,113184,430348,902208,3227782,5521457,8532035,11123256,13501056,15731968] .L)) [8,113184,430348,902208,3227782,5521457,8532035,11219035,13501056,15731968] (.N (.N .L [8,113184,430348,902208,3227782,5521457,8532043,11083800,13501056,15731968] .L) [8,113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968] (.N .L [8,113184,430348,902208,3227790,5521457,8532035,11083800,13501056,15731968] .L))) [8,113184,430348,902216,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [8,113192,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [12,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [16,24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .L)) [16,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731984] (.N (.N .L [16,113184,430348,902208,3227782,5521457,8532035,11083800,13501072,15731968] .L) [16,113184,430348,902208,3227782,5521457,8532035,12148894,13501056,15731968] .L))) [16,113184,430348,902208,3227782,5521457,8532035,13501056,15731968,16330008] (.N (.N (.N (.N .L [16,113184,430348,902208,3227782,5521457,8532051,11083800,13501056,15731968] .L) [16,113184,430348,902208,3227798,5521457,8532035,11083800,13501056,15731968] (.N .L [16,113184,430348,902224,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [16,113184,430364,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [16,113200,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [17,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [24,32,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .L))) [24,64,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.N (.N (.N .L [24,128,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .L) [24,256,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.N .L [24,512,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .L)) [24,1024,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.N (.N .L [24,2048,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .L) [24,36896,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9aaaa_ok : Tree.all (expFast true T8 8) T9aaaa = true := by decide +kernel
def T9aaab : Tree := (.N (.N (.N (.N (.N (.N .L [24,113184,135169,430348,902208,3227782,5521457,8532035,13501056,15731968] .L) [24,113184,430348,430364,902208,3227782,5521457,8532035,13501056,15731968] (.N .L [24,113184,430348,506668,902208,3227782,5521457,8532035,13501056,15731968] .L)) [24,113184,430348,902208,902232,3227782,5521457,8532035,13501056,15731968] (.N (.N .L [24,113184,430348,902208,917088,3227782,5521457,8532035,13501056,15731968] .L) [24,113184,430348,902208,1037644,3227782,5521457,8532035,13501056,15731968] (.N .L [24,113184,430348,902208,1064964,3227782,5521457,8532035,13501056,15731968] .L))) [24,113184,430348,902208,3227782,3227806,5521457,8532035,13501056,15731968] (.N (.N (.N .L [24,113184,430348,902208,3227782,3275430,5521457,8532035,13501056,15731968] .L) [24,113184,430348,902208,3227782,3658126,5521457,8532035,13501056,15731968] (.N .L [24,113184,430348,902208,3227782,4048070,5521457,8532035,13501056,15731968] .L)) [24,113184,430348,902208,3227782,5243136,5521457,8532035,13501056,15731968] (.N (.N .L [24,113184,430348,902208,3227782,5521457,5521465,8532035,13501056,15731968] .L) [24,113184,430348,902208,3227782,5521457,5634609,8532035,13501056,15731968] .L))) [24,113184,430348,902208,3227782,5521457,5689661,8532035,13501056,15731992] (.N (.N (.N (.N .L [24,113184,430348,902208,3227782,5521457,5689661,8532035,13501080,15731968] .L) [24,113184,430348,902208,3227782,5521457,5689661,8532059,13501056,15731968] (.N .L [24,113184,430348,902208,3227782,5521457,5765949,8532035,13501056,15731968] .L)) [24,113184,430348,902208,3227782,5521457,6145137,8532035,13501056,15731968] (.N (.N .L [24,113184,430348,902208,3227782,5521457,6280573,8532035,13501056,15731968] .L) [24,113184,430348,902208,3227782,5521457,7684279,8532035,13501056,15731968] (.N .L [24,113184,430348,902208,3227782,5521457,7852479,8532035,13501056,15731968] .L))) [24,113184,430348,902208,3227782,5521457,8532035,8532059,13501056,15731968] (.N (.N (.N .L [24,113184,430348,902208,3227782,5521457,8532035,8632931,13501056,15731968] .L) [24,113184,430348,902208,3227782,5521457,8532035,8827215,13501056,15731968] (.N .L [24,113184,430348,902208,3227782,5521457,8532035,9434179,13501056,15731968] .L)) [24,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992] (.N (.N .L [24,113184,430348,902208,3227782,5521457,8532035,11083800,13501080,15731968] .L) [24,113184,430348,902208,3227782,5521457,8532035,11123256,13501056,15731968] .L)))) [24,113184,430348,902208,3227782,5521457,8532035,11219035,13501056,15731968] (.N (.N (.N (.N (.N .L [24,113184,430348,902208,3227782,5521457,8532035,11396184,13501056,15731968] .L) [24,113184,430348,902208,3227782,5521457,8532035,11514140,13501056,15731968] (.N .L [24,113184,430348,902208,3227782,5521457,8532035,11759815,13501056,15731968] .L)) [24,113184,430348,902208,3227782,5521457,8532035,12148894,13501056,15731968] (.N (.N .L [24,113184,430348,902208,3227782,5521457,8532035,13501056,13501080,15731968] .L) [24,113184,430348,902208,3227782,5521457,8532035,13501056,13513411,15731968] (.N .L [24,113184,430348,902208,3227782,5521457,8532035,13501056,13538188,15731968] .L))) [24,113184,430348,902208,3227782,5521457,8532035,13501056,13613728,15731968] (.N (.N (.N .L [24,113184,430348,902208,3227782,5521457,8532035,13501056,13616832,15731968] .L) [24,113184,430348,902208,3227782,5521457,8532035,13501056,14053491,15731968] (.N .L [24,113184,430348,902208,3227782,5521457,8532035,13501056,14086527,15731968] .L)) [24,113184,430348,902208,3227782,5521457,8532035,13501056,14566065,15731968] (.N (.N .L [24,113184,430348,902208,3227782,5521457,8532035,13501056,14603197,15731968] .L) [24,113184,430348,902208,3227782,5521457,8532035,13501056,15671960,15731968] .L))) [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968,15731992] (.N (.N (.N (.N .L [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968,15814022] .L) [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968,15843104] (.N .L [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968,15875395] .L)) [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968,16010545] (.N (.N .L [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968,16162060] .L) [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968,16178493] .L)) [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968,16330008] (.N (.N (.N .L [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968,16605241] .L) [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968,16633152] (.N .L [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968,16650112] .L)) [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968,16728710] (.N (.N .L [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731992] .L) [24,113184,430348,902208,3227782,5521457,8532035,13501080,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9aaab_ok : Tree.all (expFast true T8 8) T9aaab = true := by decide +kernel
def T9aaa : Tree := .N T9aaaa [24,113184,113208,430348,902208,3227782,5521457,8532035,13501056,15731968] T9aaab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9aaa_ok : Tree.all (expFast true T8 8) T9aaa = true :=
  Tree.all_node _ _ _ _ T9aaaa_ok (by decide +kernel) T9aaab_ok
def T9aaba : Tree := (.N (.N (.N (.N (.N (.N .L [24,113184,430348,902208,3227782,5521457,8532059,13501056,15731968] .L) [24,113184,430348,902208,3227782,5521465,5689661,8532035,13501056,15731968] (.N .L [24,113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968] .L)) [24,113184,430348,902208,3227782,5521465,8532035,13501056,15731968] (.N (.N .L [24,113184,430348,902208,3227782,5689661,7684279,8532035,13501056,15731968] .L) [24,113184,430348,902208,3227782,5689661,8532035,13501056,15731968,16010545] (.N .L [24,113184,430348,902208,3227782,5689661,8532035,13501056,15731968,16605241] .L))) [24,113184,430348,902208,3227806,5521457,5689661,8532035,13501056,15731968] (.N (.N (.N .L [24,113184,430348,902208,3227806,5521457,8532035,11083800,13501056,15731968] .L) [24,113184,430348,902208,3227806,5521457,8532035,13501056,15731968] (.N .L [24,113184,430348,902232,3227782,5521457,5689661,8532035,13501056,15731968] .L)) [24,113184,430348,902232,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [24,113184,430348,902232,3227782,5521457,8532035,13501056,15731968] .L) [24,113184,430364,902208,3227782,5521457,5689661,8532035,13501056,15731968] .L))) [24,113184,430364,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [24,113184,430364,902208,3227782,5521457,8532035,13501056,15731968] .L) [24,113184,506668,902208,3227782,5521457,5689661,8532035,13501056,15731968] (.N .L [24,113184,902208,3227782,5521457,5689661,8532035,8827215,13501056,15731968] .L)) [24,113184,902208,3227782,5521457,5689661,8532035,11514140,13501056,15731968] (.N (.N .L [24,113208,430348,902208,3227782,5521457,5689661,8532035,13501056,15731968] .L) [24,113208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [24,113208,430348,902208,3227782,5521457,8532035,13501056,15731968] .L))) [32,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [32,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732000] .L) [32,113184,430348,902208,3227782,5521457,8532035,11083800,13501088,15731968] (.N .L [32,113184,430348,902208,3227782,5521457,8532035,11083832,13501056,15731968] .L)) [32,113184,430348,902208,3227782,5521457,8532067,11083800,13501056,15731968] (.N (.N .L [32,113184,430348,902208,3227814,5521457,8532035,11083800,13501056,15731968] .L) [32,113184,430348,902240,3227782,5521457,8532035,11083800,13501056,15731968] .L)))) [32,113184,430380,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N (.N .L [33,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [33,113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968] (.N .L [48,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [64,1024,113184,430348,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032] .L) [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501120,15731968] (.N .L [64,113184,430348,902208,3227782,5521457,8532035,11083864,13501056,15731968] .L))) [64,113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968] (.N (.N (.N .L [64,113184,430348,902208,3227846,5521457,8532035,11083800,13501056,15731968] .L) [64,113184,430348,917088,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [64,113184,430348,1037644,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [64,113184,430412,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [64,113248,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [65,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [66,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [128,512,113184,430348,902208,3227782,5521457,8532035,11083800,15731968] .L) [128,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732096] (.N .L [128,113184,430348,902208,3227782,5521457,8532035,11083800,14566065,15731968] .L)) [128,113184,430348,902208,3227782,5521457,8532035,11083800,15731968,16650112] (.N (.N .L [128,113184,430348,902208,3227782,5521457,8532035,11083928,13501056,15731968] .L) [128,113184,430348,902208,3227782,5521457,8532163,11083800,13501056,15731968] .L)) [128,113184,430348,902208,3227782,5521585,8532035,11083800,13501056,15731968] (.N (.N (.N .L [128,113184,430348,902336,3227782,5521457,8532035,11083800,13501056,15731968] .L) [128,113184,430476,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [128,113312,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [130,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [132,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [256,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9aaba_ok : Tree.all (expFast true T8 8) T9aaba = true := by decide +kernel
def T9aabb : Tree := (.N (.N (.N (.N (.N (.N .L [256,113184,430348,902208,3227782,5521457,8532035,11084056,13501056,15731968] .L) [256,113184,430348,902208,3227782,5521457,8532291,11083800,13501056,15731968] (.N .L [256,113184,430348,902208,3227782,5521713,8532035,11083800,13501056,15731968] .L)) [256,113184,430348,902208,3228038,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [256,113184,430348,902464,3227782,5521457,8532035,11083800,13501056,15731968] .L) [256,113440,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [260,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [260,113184,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.N (.N (.N .L [264,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [512,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480] (.N .L [512,113184,430348,902208,3227782,5521457,8532035,11083800,13513411,15731968] .L)) [512,113184,430348,902208,3227782,5521457,8532035,11083800,13538188,15731968] (.N (.N .L [512,113184,430348,902208,3227782,5521457,8532035,11084312,13501056,15731968] .L) [512,113184,430348,902208,3227782,5521457,8532547,11083800,13501056,15731968] .L))) [512,113184,430348,902208,3227782,5521969,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [512,113184,430348,902208,3228294,5521457,8532035,11083800,13501056,15731968] .L) [512,113184,430348,902720,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [512,113184,430860,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [544,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [640,113184,430348,902208,3227782,3275430,5521457,8532035,11083800,15731968] .L) [640,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,15731968] (.N .L [640,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [640,113184,430348,902208,3227782,5521457,8532035,11083800,15731968] (.N (.N (.N .L [1024,113184,430348,902208,3227782,5521457,8532035,11083800,13502080,15731968] .L) [1024,113184,430348,902208,3227782,5521457,8532035,11084824,13501056,15731968] (.N .L [1024,113184,430348,902208,3227782,5521457,8533059,11083800,13501056,15731968] .L)) [1024,113184,430348,902208,3227782,5522481,8532035,11083800,13501056,15731968] (.N (.N .L [1024,113184,430348,902208,3228806,5521457,8532035,11083800,13501056,15731968] .L) [1024,113184,430348,3227782,4048070,5521457,8532035,11083800,13501056,15731968] .L)))) [1024,113184,430348,3227782,5521457,6145137,8532035,11083800,13501056,15731968] (.N (.N (.N (.N (.N .L [1024,113184,431372,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [1024,114208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [1088,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [1088,113184,430348,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.N (.N .L [1088,113184,430348,3227782,5521457,8532035,11083800,13501056,15731968] .L) [1088,113184,430348,3227782,5521457,8532035,11083800,13501056,15731968,15875395] (.N .L [1280,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [2048,113184,430348,902208,3227782,5521457,8532035,11083800,13503104,15731968] (.N (.N (.N .L [2048,113184,430348,902208,3227782,5521457,8532035,11085848,13501056,15731968] .L) [2048,113184,430348,902208,3227782,5521457,8534083,11083800,13501056,15731968] (.N .L [2048,113184,430348,902208,3227782,5523505,8532035,11083800,13501056,15731968] .L)) [2048,113184,430348,902208,3229830,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [2048,113184,430348,904256,3227782,5521457,8532035,11083800,13501056,15731968] .L) [2048,113184,432396,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [2080,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [2304,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [2560,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [3072,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [12289,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [12290,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [12320,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [12352,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [12800,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [14336,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [36868,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [36872,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [36896,113184,430380,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [36920,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9aabb_ok : Tree.all (expFast true T8 8) T9aabb = true := by decide +kernel
def T9aab : Tree := .N T9aaba [256,113184,430348,902208,3227782,5521457,8532035,11083800,13501312,15731968] T9aabb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9aab_ok : Tree.all (expFast true T8 8) T9aab = true :=
  Tree.all_node _ _ _ _ T9aaba_ok (by decide +kernel) T9aabb_ok
def T9aa : Tree := .N T9aaa [24,113184,430348,902208,3227782,5521457,8532059,11083800,13501056,15731968] T9aab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9aa_ok : Tree.all (expFast true T8 8) T9aa = true :=
  Tree.all_node _ _ _ _ T9aaa_ok (by decide +kernel) T9aab_ok
def T9abaa : Tree := (.N (.N (.N (.N (.N (.N .L [37376,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [37408,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [38912,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [38944,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [45088,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [65538,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [65540,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [65568,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [65664,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [66048,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [67584,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [73736,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [73744,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [73752,113184,430348,902208,3227782,5521457,5689661,8532035,13501056,15731968] .L))) [73752,113184,430348,902208,3227782,5521457,5765949,8532035,13501056,15731968] (.N (.N (.N (.N .L [73752,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [73752,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.N .L [73760,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [74240,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [75776,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [81922,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [81924,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [81984,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [82048,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [82944,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [98336,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [98368,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [98816,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [99328,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)))) [100352,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N (.N .L [102432,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,113185,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,113186,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,113188,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,113192,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,113200,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,113208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [113184,113248,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,113312,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,113440,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,114208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,135169,430349,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,135170,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,135171,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [113184,135172,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [113184,135176,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,135193,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,135232,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,135233,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,135424,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,143361,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,167969,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [113184,244257,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,262145,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,262148,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,262152,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,262160,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,262176,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,262400,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9abaa_ok : Tree.all (expFast true T8 8) T9abaa = true := by decide +kernel
def T9abab : Tree := (.N (.N (.N (.N (.N (.N .L [113184,278544,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,278560,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,278592,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,279552,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,294916,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,294920,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,294976,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [113184,295168,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,295936,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,311320,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,311360,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,312320,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,315424,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,393220,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [113184,393224,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [113184,393344,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,393472,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,393728,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,430349,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,430350,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,430364,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,430380,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [113184,430348,430412,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,430476,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,430860,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,431372,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,432396,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,446465,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,589832,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)))) [113184,430348,589840,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N (.N .L [113184,430348,589848,902208,3227782,5521457,5689661,8532035,13501056,15731968] .L) [113184,430348,589848,902208,3227782,5521457,6280573,8532035,13501056,15731968] (.N .L [113184,430348,589848,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,589848,902208,3227782,5521457,8532035,13501056,15731968] (.N (.N .L [113184,430348,589888,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,590848,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,786496,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [113184,430348,786560,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,786944,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,787456,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,902209,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,902210,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,902212,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,902216,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [113184,430348,902208,902224,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [113184,430348,902208,902232,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,902240,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,902336,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,902464,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,902720,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,904256,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,906336,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,1037377,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,1048428,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,1064961,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,1064962,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,1064964,3227782,5521461,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,1064966,3227782,5521457,8532035,11083800,13501056,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9abab_ok : Tree.all (expFast true T8 8) T9abab = true := by decide +kernel
def T9aba : Tree := .N T9abaa [113184,278529,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] T9abab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9aba_ok : Tree.all (expFast true T8 8) T9aba = true :=
  Tree.all_node _ _ _ _ T9abaa_ok (by decide +kernel) T9abab_ok
def T9abba : Tree := (.N (.N (.N (.N (.N (.N .L [113184,430348,902208,1064988,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,1064992,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,1065088,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,1065092,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,1101860,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,1130500,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,1178148,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [113184,430348,902208,1200133,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,1359876,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,1950788,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,2162690,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,2162692,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,2162696,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,2162704,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [113184,430348,902208,2162712,3227782,5521457,5689661,8532035,13501056,15731968] (.N (.N (.N (.N .L [113184,430348,902208,2162712,3227782,5521457,7852479,8532035,13501056,15731968] .L) [113184,430348,902208,2162712,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,2162712,3227782,5521457,8532035,13501056,15731968] .L)) [113184,430348,902208,2162816,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3145730,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3145732,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3145856,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [113184,430348,902208,3145984,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3146752,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3147776,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3162116,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,3227783,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,3227790,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,3227798,5521457,8532035,11083800,13501056,15731968] .L)))) [113184,430348,902208,3227782,3227806,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,3227814,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,3227846,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,3228038,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,3228294,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,3228806,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,3229830,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,3264678,5521457,8532035,11083800,13501056,15731968] .L))) [113184,430348,902208,3227782,3362951,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,3668910,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,4062950,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,4183502,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,4456449,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,4456464,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,4456480,5521457,8532035,11083800,13501056,15731968] .L))) [113184,430348,902208,3227782,4456576,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [113184,430348,902208,3227782,4456960,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,4587544,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,4587648,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,4588032,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,4591617,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,4624416,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5242881,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5242896,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5242912,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5243136,5521713,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5243160,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5243904,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5244160,5521457,8532035,11083800,13501056,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9abba_ok : Tree.all (expFast true T8 8) T9abba = true := by decide +kernel
def T9abbb : Tree := (.N (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5245184,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5259524,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5280032,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5356320,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5378305,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,5521459,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,5521461,8532035,11083800,13501056,15731968] .L))) [113184,430348,902208,3227782,5521457,5521465,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,5521521,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,5521585,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,5521713,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,5521969,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,5522481,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,5523505,8532035,11083800,13501056,15731968] .L))) [113184,430348,902208,3227782,5521457,5554432,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,5636352,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,5652484,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,5689661,8396824,8532035,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,5689661,8532035,8912920,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,10485784,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731969] (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731970] .L))) [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731972] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731976] .L) [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731984] (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731992] .L)) [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15732000] (.N (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15732032] .L) [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15732096] .L)))) [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15732480] (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501057,15731968] .L) [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501058,15731968] (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501060,15731968] .L)) [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501064,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501072,15731968] .L) [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501080,15731968] (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501088,15731968] .L))) [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501120,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501312,15731968] .L) [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13502080,15731968] (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13503104,15731968] .L)) [113184,430348,902208,3227782,5521457,5689661,8532035,11083801,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083802,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,5689661,8532035,11083804,13501056,15731968] .L))) [113184,430348,902208,3227782,5521457,5689661,8532035,11083832,13501056,15731968] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083864,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,5689661,8532035,11083928,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11084056,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,5689661,8532035,11084312,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11084824,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,5689661,8532035,11085848,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,5689661,8532039,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,5689661,8532043,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,5689661,8532051,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,5689661,8532059,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,5689661,8532067,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,5689661,8532163,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,5689661,8532291,11083800,13501056,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9abbb_ok : Tree.all (expFast true T8 8) T9abbb = true := by decide +kernel
def T9abb : Tree := .N T9abba [113184,430348,902208,3227782,5244928,5521457,8532035,11083800,13501056,15731968] T9abbb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9abb_ok : Tree.all (expFast true T8 8) T9abb = true :=
  Tree.all_node _ _ _ _ T9abba_ok (by decide +kernel) T9abbb_ok
def T9ab : Tree := .N T9aba [113184,430348,902208,1064976,3227782,5521457,8532035,11083800,13501056,15731968] T9abb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9ab_ok : Tree.all (expFast true T8 8) T9ab = true :=
  Tree.all_node _ _ _ _ T9aba_ok (by decide +kernel) T9abb_ok
def T9a : Tree := .N T9aa [37120,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] T9ab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9a_ok : Tree.all (expFast true T8 8) T9a = true :=
  Tree.all_node _ _ _ _ T9aa_ok (by decide +kernel) T9ab_ok
def T9baaa : Tree := (.N (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,5689661,8533059,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,5689661,8534083,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,5689663,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,5689725,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,5689789,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,5690173,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,5690685,8532035,11083800,13501056,15731968] .L))) [113184,430348,902208,3227782,5521457,5691709,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,5765949,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,6145344,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,6159985,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,6280573,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,6291325,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,7340288,8532035,11083800,13501056,15731968] .L))) [113184,430348,902208,3227782,5521457,7422342,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,7731895,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,7852479,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,7863231,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8242423,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8377855,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8388609,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8388610,8532035,11083800,13501056,15731968] .L))) [113184,430348,902208,3227782,5521457,8388672,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8388864,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8389632,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8390656,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8396801,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8396802,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8396808,8532035,11083800,13501056,15731968] .L)))) [113184,430348,902208,3227782,5521457,8396816,8532035,11083800,13501056,15731968] (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8396824,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8396824,8532035,13501056,14086527,15731968] (.N .L [113184,430348,902208,3227782,5521457,8396824,8532035,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8396864,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8519681,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8519682,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8519744,8532035,11083800,13501056,15731968] .L))) [113184,430348,902208,3227782,5521457,8519808,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8520192,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8523777,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,8532039,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,8532043,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,8532051,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,8532059,11083800,13501056,15731968] .L))) [113184,430348,902208,3227782,5521457,8532035,8532067,11083800,13501056,15731968] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,8532163,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,8532291,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,8532547,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,8533059,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,8534083,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,8564835,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,8895343,11083800,13501056,15731968] .L))) [113184,430348,902208,3227782,5521457,8532035,8912904,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,8912912,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,8912920,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,8912920,13501056,14603197,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,8912920,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,8913024,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,8913408,11083800,13501056,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9baaa_ok : Tree.all (expFast true T8 8) T9baaa = true := by decide +kernel
def T9baab : Tree := (.N (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,9436771,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,9596999,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,10485768,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,10485776,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,10485784,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,10485784,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,10485784,13501056,15731968,16178493] .L))) [113184,430348,902208,3227782,5521457,8532035,10486016,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,10486784,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,10487808,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,11083801,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,11083802,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,11083804,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,11083832,13501056,15731968] .L))) [113184,430348,902208,3227782,5521457,8532035,11083800,11083864,13501056,15731968] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,11083928,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,11084056,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,11084312,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,11084824,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,11085848,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,11120696,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,11218969,13501056,15731968] .L))) [113184,430348,902208,3227782,5521457,8532035,11083800,11254395,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,11402872,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,11514207,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,11516732,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,11531355,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,11531612,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,11795175,13501056,15731968] .L)))) [113184,430348,902208,3227782,5521457,8532035,11083800,12054991,13501056,15731968] (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,12148764,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,12188350,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,12284127,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,12444894,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,12579230,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,12580039,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,12583040,13501056,15731968] .L))) [113184,430348,902208,3227782,5521457,8532035,11083800,12583168,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,12583424,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,12583936,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,12584960,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13501057,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13501058,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13501060,15731968] .L))) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13501064,15731968] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13501072,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13501080,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13501088,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13501120,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13501312,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13502080,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13503104,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13505153,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13537952,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13546447,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13613795,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13613996,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13621196,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9baab_ok : Tree.all (expFast true T8 8) T9baab = true := by decide +kernel
def T9baa : Tree := .N T9baaa [113184,430348,902208,3227782,5521457,8532035,9434447,11083800,13501056,15731968] T9baab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9baa_ok : Tree.all (expFast true T8 8) T9baa = true :=
  Tree.all_node _ _ _ _ T9baaa_ok (by decide +kernel) T9baab_ok
def T9baba : Tree := (.N (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13631200,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13631744,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13775171,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14086527,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14154355,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14154623,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14549888,15731968] .L))) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14566020,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14578419,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14603197,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14611455,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14665457,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14669821,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14677107,15731968] .L))) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14677375,15731968] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14678705,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14678973,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15676123,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15709084,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15710904,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15722200,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15731969] .L))) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15731970] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15731972] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15731976] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15731984] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15731992] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15732000] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15732032] .L)))) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15732096] (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15732480] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15748356] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15768864] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15859622] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15867137] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15957447] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15974243] .L))) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16076215] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16121649] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16153971] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16170319] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16178493] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16186751] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16216311] .L))) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16236332] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16244110] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16244159] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16249343] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16252733] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16326936] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16346526] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16367416] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16465243] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16605375] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16608569] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16633201] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16633286] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16639097] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9baba_ok : Tree.all (expFast true T8 8) T9baba = true := by decide +kernel
def T9babb : Tree := (.N (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16644665] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16645984] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16662467] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16666545] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16686988] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16703421] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16723864] .L))) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16728759] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16732038] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16736926] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16736953] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16740475] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16741063] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16760092] .L))) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16760736] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16762566] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16764864] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16765838] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16765887] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16768332] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16768381] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731969] .L))) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731970] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731972] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731976] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731984] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731992] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732000] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732032] .L)))) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732096] (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15732480] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15814022,15875395] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15814022,16162060] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15814022,16650112] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15843104,16010545] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15843104,16650112] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15875395,16010545] .L))) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15875395,16633152] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,16010545,16330008] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,16162060,16330008] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,16178493,16330008] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501057,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501058,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501060,15731968] .L))) [113184,430348,902208,3227782,5521457,8532035,11083800,13501064,15731968] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501072,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501080,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501088,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501120,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501312,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13502080,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13503104,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13513411,13616832,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13513411,14566065,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13513411,15731968,16650112] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13513411,15731968,16728710] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13538188,14566065,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13538188,15671960,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9babb_ok : Tree.all (expFast true T8 8) T9babb = true := by decide +kernel
def T9bab : Tree := .N T9baba [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16641368] T9babb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9bab_ok : Tree.all (expFast true T8 8) T9bab = true :=
  Tree.all_node _ _ _ _ T9baba_ok (by decide +kernel) T9babb_ok
def T9ba : Tree := .N T9baa [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13629123,15731968] T9bab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9ba_ok : Tree.all (expFast true T8 8) T9ba = true :=
  Tree.all_node _ _ _ _ T9baa_ok (by decide +kernel) T9bab_ok
def T9bbaa : Tree := (.N (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13538188,15731968,16728710] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13613728,14566065,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13613728,15731968,16650112] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13616832,15731968,16650112] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,14566065,15671960,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,14603197,15671960,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083801,13501056,15731968] .L))) [113184,430348,902208,3227782,5521457,8532035,11083802,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083804,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083832,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083864,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11083928,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11084056,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11084312,13501056,15731968] .L))) [113184,430348,902208,3227782,5521457,8532035,11084824,13501056,15731968] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11085848,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11123256,12148894,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11123256,13501056,15671960,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11123256,13501056,15731968,16330008] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11123256,13501056,15731968,16605241] .L) [113184,430348,902208,3227782,5521457,8532035,11219035,11396184,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11219035,12148894,13501056,15731968] .L))) [113184,430348,902208,3227782,5521457,8532035,11219035,13501056,15731968,16330008] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11219035,13501056,15731968,16605241] .L) [113184,430348,902208,3227782,5521457,8532035,11396184,13501056,15731968,16330008] (.N .L [113184,430348,902208,3227782,5521457,8532035,11514140,12148894,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11514140,13501056,15731968,16330008] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,12148894,13501056,15671960,15731968] .L) [113184,430348,902208,3227782,5521457,8532039,11083800,13501056,15731968] .L)))) [113184,430348,902208,3227782,5521457,8532043,11083800,13501056,15731968] (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532051,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532059,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532067,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8532163,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532291,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532547,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8533059,11083800,13501056,15731968] .L))) [113184,430348,902208,3227782,5521457,8534083,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8632931,11083800,13501056,13513411,15731968] .L) [113184,430348,902208,3227782,5521457,8632931,11083800,13501056,14053491,15731968] (.N .L [113184,430348,902208,3227782,5521457,8632931,11083800,13501056,15731968,15875395] .L)) [113184,430348,902208,3227782,5521457,8827215,11083800,11219035,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8827215,11083800,11759815,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8827215,11083800,13501056,15731968,15875395] .L))) [113184,430348,902208,3227782,5521457,9434179,11083800,13501056,15731968,15875395] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,11083800,11219035,13501056,14053491,15731968] .L) [113184,430348,902208,3227782,5521457,11083800,11219035,13501056,14086527,15731968] (.N .L [113184,430348,902208,3227782,5521457,11083800,11759815,13501056,13513411,15731968] .L)) [113184,430348,902208,3227782,5521459,5689661,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521459,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521461,5689661,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521461,7684279,8532035,11083800,13501056,15731968] .L))) [113184,430348,902208,3227782,5521461,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521465,5689661,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521465,8532035,11083800,13501056,15731968,16605241] .L)) [113184,430348,902208,3227782,5521521,5689661,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521521,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521585,5689661,8532035,11083800,13501056,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9bbaa_ok : Tree.all (expFast true T8 8) T9bbaa = true := by decide +kernel
def T9bbab : Tree := (.N (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521713,5689661,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521713,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521713,8532035,11083800,13501056,15731968,16010545] .L)) [113184,430348,902208,3227782,5521969,5689661,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521969,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5522481,5689661,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5522481,8532035,11083800,13501056,15731968] .L))) [113184,430348,902208,3227782,5523505,5689661,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5523505,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5634609,8532035,11083800,13501056,14566065,15731968] (.N .L [113184,430348,902208,3227782,5634609,8532035,11083800,13501056,15731968,16010545] .L)) [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16076215] (.N (.N .L [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605375] .L) [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16608569] .L))) [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15843104,16010545] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15875395,16010545] .L) [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,16010545,16330008] (.N .L [113184,430348,902208,3227782,5689661,8532035,11123256,13501056,15731968,16605241] .L)) [113184,430348,902208,3227782,5689661,8532035,11219035,13501056,15731968,16605241] (.N (.N .L [113184,430348,902208,3227782,5765949,8532035,11083800,13501056,15731968,16010545] .L) [113184,430348,902208,3227782,6145137,8532035,11083800,13501056,14053491,15731968] (.N .L [113184,430348,902208,3227782,6145137,8532035,11083800,13501056,15731968,16010545] .L))) [113184,430348,902208,3227782,6280573,8532035,11083800,13501056,15731968,16010545] (.N (.N (.N .L [113184,430348,902208,3227782,7684279,8532035,11083800,13501056,14053491,15731968] .L) [113184,430348,902208,3227782,7684279,8532035,11083800,13501056,14086527,15731968] (.N .L [113184,430348,902208,3227782,7684279,8532035,11083800,13501056,14566065,15731968] .L)) [113184,430348,902208,3227782,7684279,8532035,11083800,13501056,14603197,15731968] (.N (.N .L [113184,430348,902208,3227783,5521457,5689661,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227783,5521457,8532035,11083800,13501056,15731968] .L)))) [113184,430348,902208,3227790,5521457,5689661,8532035,11083800,13501056,15731968] (.N (.N (.N (.N (.N .L [113184,430348,902208,3227790,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227798,5521457,5689661,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227798,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3227806,5521457,5689661,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227806,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227814,5521457,5689661,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227814,5521457,8532035,11083800,13501056,15731968] .L))) [113184,430348,902208,3227846,5521457,5689661,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227846,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3228038,5521457,5689661,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3228038,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3228294,5521457,5689661,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3228294,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3228806,5521457,5689661,8532035,11083800,13501056,15731968] .L))) [113184,430348,902208,3228806,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [113184,430348,902208,3229830,5521457,5689661,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3229830,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3275430,5521457,7684279,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3275430,5521457,8532035,11083800,13501056,15731968,15814022] (.N (.N .L [113184,430348,902208,3275430,5521457,8532035,11083800,13501056,15731968,16728710] .L) [113184,430348,902208,3275430,5689661,7684279,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3658126,5521457,8532035,11083800,12148894,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3658126,5521457,8532035,11083800,13501056,15731968,15814022] .L) [113184,430348,902208,4048070,5521457,8532035,11083800,11759815,13501056,15731968] (.N .L [113184,430348,902208,4048070,5521457,8532035,11083800,13501056,15731968,15814022] .L)) [113184,430348,902208,5521457,7684279,8532035,11083800,11759815,13501056,15731968] (.N (.N .L [113184,430348,902208,5521457,7684279,8532035,11083800,12148894,13501056,15731968] .L) [113184,430348,902208,5521457,7852479,8532035,11083800,12148894,13501056,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9bbab_ok : Tree.all (expFast true T8 8) T9bbab = true := by decide +kernel
def T9bba : Tree := .N T9bbaa [113184,430348,902208,3227782,5521585,8532035,11083800,13501056,15731968] T9bbab
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9bba_ok : Tree.all (expFast true T8 8) T9bba = true :=
  Tree.all_node _ _ _ _ T9bbaa_ok (by decide +kernel) T9bbab_ok
def T9bbba : Tree := (.N (.N (.N (.N (.N (.N .L [113184,430348,902208,5689661,7684279,8532035,11083800,12148894,13501056,15731968] .L) [113184,430348,902209,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902209,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902210,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902210,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902212,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902212,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [113184,430348,902216,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902216,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902224,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902224,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430348,902232,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902232,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,902240,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L))) [113184,430348,902240,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [113184,430348,902336,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L) [113184,430348,902336,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902464,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L)) [113184,430348,902464,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902720,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L) [113184,430348,902720,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,904256,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L))) [113184,430348,904256,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,917088,3227782,4048070,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,917088,3227782,5521457,6145137,8532035,11083800,13501056,15731968] (.N .L [113184,430348,917088,3227782,5521457,8532035,11083800,13501056,13616832,15731968] .L)) [113184,430348,917088,3227782,5521457,8532035,11083800,13501056,15731968,16633152] (.N (.N .L [113184,430348,1037644,3227782,4048070,5521457,8532035,11083800,13501056,15731968] .L) [113184,430348,1037644,3227782,5521457,6145137,8532035,11083800,13501056,15731968] .L)))) [113184,430348,1037644,3227782,5521457,8532035,11083800,11396184,13501056,15731968] (.N (.N (.N (.N (.N .L [113184,430348,1037644,3227782,5521457,8532035,11083800,13501056,15731968,16633152] .L) [113184,430348,3227782,4048070,5521457,8532035,9434179,11083800,13501056,15731968] (.N .L [113184,430348,3227782,4048070,5521457,8532035,11083800,13501056,13616832,15731968] .L)) [113184,430348,3227782,5521457,6145137,8532035,9434179,11083800,13501056,15731968] (.N (.N .L [113184,430348,3227782,5521457,6145137,8532035,11083800,11396184,13501056,15731968] .L) [113184,430348,3227782,5521457,6280573,8532035,11083800,11396184,13501056,15731968] (.N .L [113184,430349,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L))) [113184,430349,902208,3227782,5521457,8532035,8827215,11083800,13501056,15731968] (.N (.N (.N .L [113184,430349,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,430350,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.N .L [113184,430350,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430364,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430364,902208,3227782,5521457,8532035,11083800,11514140,13501056,15731968] .L) [113184,430364,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [113184,430380,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [113184,430380,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L) [113184,430380,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430412,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L)) [113184,430412,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430476,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L) [113184,430476,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,430860,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430860,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,431372,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.N .L [113184,431372,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113184,432396,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.N (.N .L [113184,432396,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113184,506668,902208,3227782,5521457,8532035,11083800,13501056,13538188,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9bbba_ok : Tree.all (expFast true T8 8) T9bbba = true := by decide +kernel
def T9bbbb : Tree := (.N (.N (.N (.N (.N (.N .L [113184,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968,16162060] .L) [113184,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968,16178493] (.N .L [113184,506668,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] .L)) [113184,506668,902208,3227782,5689661,8532035,11083800,13501056,15731968,16010545] (.N (.N .L [113184,506668,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241] .L) [113184,902208,1037644,3227782,5521457,8532035,8827215,11083800,13501056,15731968] (.N .L [113184,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968,16162060] .L))) [113184,902208,3227782,3658126,5521457,8532035,8827215,11083800,13501056,15731968] (.N (.N (.N .L [113184,902208,3227782,3658126,5521457,8532035,11083800,13501056,13538188,15731968] .L) [113184,902208,3227782,5521457,5689661,8532035,8895343,11083800,13501056,15731968] (.N .L [113184,902208,3227782,5521457,5689661,8532035,11083800,11514207,13501056,15731968] .L)) [113184,902208,3227782,5521457,5689661,8532035,11083800,11516732,13501056,15731968] (.N (.N .L [113184,902208,3227782,5521457,5689661,8532035,11514140,12148894,13501056,15731968] .L) [113184,902208,3227782,5521457,5689661,8532035,11514140,13501056,15731968,16330008] .L))) [113184,902208,3227782,5521457,5689661,8827215,11083800,11219035,13501056,15731968] (.N (.N (.N (.N .L [113184,902208,3227782,5521457,5689661,8827215,11083800,11759815,13501056,15731968] .L) [113184,902208,3227782,5521457,5689661,8827215,11083800,13501056,15731968,15875395] (.N .L [113184,902208,3227782,5521457,6280573,8532035,8827215,11083800,13501056,15731968] .L)) [113184,902208,3227782,5521457,7852479,8532035,8827215,11083800,13501056,15731968] (.N (.N .L [113184,902208,3227782,5689661,7684279,8532035,8827215,11083800,13501056,15731968] .L) [113184,902208,3227782,5689661,7684279,8532035,11083800,11514140,13501056,15731968] (.N .L [113184,902208,3227782,5689661,8532035,8827215,11083800,13501056,15731968,16010545] .L))) [113184,902208,3227782,5689661,8532035,8827215,11083800,13501056,15731968,16605241] (.N (.N (.N .L [113184,902208,3227782,5689661,8532035,11083800,11514140,13501056,15731968,16010545] .L) [113184,902208,3227782,5689661,8532035,11083800,11514140,13501056,15731968,16605241] (.N .L [113185,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L)) [113185,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113186,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L) [113186,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)))) [113188,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.N (.N (.N (.N (.N .L [113188,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113192,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.N .L [113192,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113200,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.N (.N .L [113200,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113208,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.N .L [113208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L))) [113248,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113248,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [113312,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.N .L [113312,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)) [113440,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.N (.N .L [113440,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [114208,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L))) [114208,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [430348,506668,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968] .L) [430348,506668,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968] (.N .L [430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968,15843104] .L)) [430348,902208,917088,3227782,5521457,8532035,8632931,11083800,13501056,15731968] (.N (.N .L [430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968,15843104] .L) [430348,902208,3227782,3275430,5521457,8532035,8632931,11083800,13501056,15731968] .L)) [430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,13613728,15731968] (.N (.N (.N .L [430348,902208,3227782,5521457,5634609,8532035,8632931,11083800,13501056,15731968] .L) [430348,902208,3227782,5521457,5634609,8532035,11083800,11123256,13501056,15731968] (.N .L [430348,902208,3227782,5521457,5765949,8532035,11083800,11123256,13501056,15731968] .L)) [506668,902208,3227782,3275430,5521457,5689661,8532035,11083800,13501056,15731968] (.N (.N .L [506668,902208,3227782,5521457,5689661,8532035,11083800,11123256,13501056,15731968] .L) [506668,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968,15843104] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9bbbb_ok : Tree.all (expFast true T8 8) T9bbbb = true := by decide +kernel
def T9bbb : Tree := .N T9bbba [113184,506668,902208,3227782,5521457,8532035,11083800,13501056,14603197,15731968] T9bbbb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9bbb_ok : Tree.all (expFast true T8 8) T9bbb = true :=
  Tree.all_node _ _ _ _ T9bbba_ok (by decide +kernel) T9bbbb_ok
def T9bb : Tree := .N T9bba [113184,430348,902208,5689661,7684279,8532035,11083800,11759815,13501056,15731968] T9bbb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9bb_ok : Tree.all (expFast true T8 8) T9bb = true :=
  Tree.all_node _ _ _ _ T9bba_ok (by decide +kernel) T9bbb_ok
def T9b : Tree := .N T9ba [113184,430348,902208,3227782,5521457,8532035,11083800,13538188,15731968,16650112] T9bb
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9b_ok : Tree.all (expFast true T8 8) T9b = true :=
  Tree.all_node _ _ _ _ T9ba_ok (by decide +kernel) T9bb_ok
def T9 : Tree := .N T9a [113184,430348,902208,3227782,5521457,5689661,8532547,11083800,13501056,15731968] T9b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T9_ok : Tree.all (expFast true T8 8) T9 = true :=
  Tree.all_node _ _ _ _ T9a_ok (by decide +kernel) T9b_ok
def T10a : Tree := (.N (.N (.N (.N (.N (.N .L [1,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L) [1,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [2,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L)) [2,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [4,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L) [4,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [8,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L))) [8,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [16,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L) [16,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [24,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L)) [24,113184,430348,902208,3227782,5521457,5689661,8532035,13501056,15731968] (.N (.N .L [24,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L) [24,113184,430348,902208,3227782,5521457,8532035,13501056,15731968] (.N .L [32,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L)))) [32,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [64,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L) [64,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [128,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L)) [128,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [256,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L) [256,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [512,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L))) [512,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [1024,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L) [1024,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [2048,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L)) [2048,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [36896,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L) [36896,113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,135169,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L))))) [113184,135169,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N (.N .L [113184,430348,506668,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L) [113184,430348,506668,902208,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,917088,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,917088,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,1037644,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,1037644,3227782,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,1064964,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L))) [113184,430348,902208,1064964,3227782,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,3275430,5521457,5689661,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,3275430,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,3658126,5521457,5689661,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,3658126,5521457,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,4048070,5521457,5689661,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,4048070,5521457,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5243136,5521457,5689661,8532035,11083800,13501056,15731968] .L)))) [113184,430348,902208,3227782,5243136,5521457,8532035,11083800,13501056,15731968] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,5634609,5689661,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,5634609,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,5689661,5765949,8532035,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,5689661,6145137,8532035,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,5689661,6280573,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,5689661,7684279,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,5689661,7852479,8532035,11083800,13501056,15731968] .L))) [113184,430348,902208,3227782,5521457,5689661,8532035,8632931,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,8827215,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,5689661,8532035,9434179,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,11123256,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,11219035,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,11396184,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,11514140,13501056,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T10a_ok : Tree.all (expFast true T9 9) T10a = true := by decide +kernel
def T10b : Tree := (.N (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,12148894,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,13513411,15731968] (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,13538188,15731968] .L)) [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,13613728,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,13616832,15731968] .L) [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,14053491,15731968] (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,14086527,15731968] .L))) [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,14566065,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,14603197,15731968] .L) [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15671960,15731968] (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968,15814022] .L)) [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968,15843104] (.N (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968,15875395] .L) [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968,16010545] (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968,16162060] .L)))) [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968,16178493] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968,16330008] .L) [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968,16605241] (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968,16633152] .L)) [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968,16650112] (.N (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968,16728710] .L) [113184,430348,902208,3227782,5521457,5765949,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,6145137,8532035,11083800,13501056,15731968] .L))) [113184,430348,902208,3227782,5521457,6280573,8532035,11083800,13501056,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,7684279,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,7852479,8532035,11083800,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,8632931,11083800,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,8827215,11083800,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,9434179,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,11123256,13501056,15731968] .L)))) [113184,430348,902208,3227782,5521457,8532035,11083800,11219035,13501056,15731968] (.N (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,11396184,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,11514140,13501056,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,11759815,13501056,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,12148894,13501056,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13513411,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13538188,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13613728,15731968] .L))) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,13616832,15731968] (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14053491,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14086527,15731968] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14566065,15731968] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,14603197,15731968] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15671960,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15814022] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15843104] .L)))) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,15875395] (.N (.N (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16010545] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16162060] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16178493] .L)) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16330008] (.N (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16605241] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16633152] (.N .L [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16650112] .L))) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968,16728710] (.N (.N (.N .L [113184,430348,902208,3227782,5689661,7684279,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16010545] (.N .L [113184,430348,902208,3227782,5689661,8532035,11083800,13501056,15731968,16605241] .L)) [113184,506668,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] (.N (.N .L [113184,902208,3227782,5521457,5689661,8532035,8827215,11083800,13501056,15731968] .L) [113184,902208,3227782,5521457,5689661,8532035,11083800,11514140,13501056,15731968] .L)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T10b_ok : Tree.all (expFast true T9 9) T10b = true := by decide +kernel
def T10 : Tree := .N T10a [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,11759815,13501056,15731968] T10b
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T10_ok : Tree.all (expFast true T9 9) T10 = true :=
  Tree.all_node _ _ _ _ T10a_ok (by decide +kernel) T10b_ok
def T11 : Tree := (.N (.N .L [113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968] .L) [113184,430348,902208,3227782,5521457,8532035,11083800,13501056,15731968] .L)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem T11_ok : Tree.all (expFast true T10 10) T11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem start_ok : subsAll base10 (closed T11 11) = true := by decide +kernel

theorem noStart : NoStart true 11 :=
  start_sound (level_fast (level_fast (level_fast (level_fast (level_fast (level_fast (level_fast (level_fast (level_fast (level_fast (level_fast (inv_leaf true) T1_ok) T2_ok) T3_ok) T4_ok) T5_ok) T6_ok) T7_ok) T8_ok) T9_ok) T10_ok) T11_ok) start_ok

end PEqualNP.Outside.L_meta_3420

theorem PEqualNP.Outside.L_meta_3420 : ¬ ∃ t : List (BitVec 24), let B : List (BitVec 24) := 0 :: 16777215 :: [5521457, 8532035, 3227782, 430348, 11083800, 113184, 902208, 13501056, 15731968, 5689661];
      t.length ≤ 11 ∧ (4095 : BitVec 24) ∈ t ∧ ∀ (j : ℕ) (hj : j < t.length),
        (∀ d ∈ B ++ t.take j, ¬ ((t[j] &&& 4095) &&& ~~~d = 0 ∧ (d &&& ~~~t[j]) &&& 16773120 = 0)) ∧
        ∃ u ∈ B ++ t.take j, ∃ v ∈ B ++ t.take j, t[j] = u &&& v ∨ t[j] = u ||| v :=
  PEqualNP.Outside.L_meta_3420.search_sound 11 PEqualNP.Outside.L_meta_3420.noStart

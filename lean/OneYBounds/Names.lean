import OneYBounds.Val
import Z2BM4.Converse.OrdinalTypes

/-!
# Names and the first gap

upper.md §5 items 5 and 6. A name is the type of the value of a term (`Val`).
`Raw n t` says that the term `n` has a value of type `t`. The names are ordered by
their types (`FirstGap.canonicalNames`), and `OrdinalTypes.gapEndpoints` gives the
least unnamed type `ν₀` with the two cases (a) and (b) (`gap`).

A term has a value when its clause of `Val.Clause` holds at some point; the least
such point is the value (`val_winK`, `val_winS`, `val_goodK`, `val_goodS`).
-/

namespace OneYBounds.Names

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Arith (Tm Fm push push_zero push_succ)
open Arith3 (Fm3 inCls Cls)
open Form Check Supply SoundForm Keys Resemble CodeForm Top Good Val
open Z2BM4.DiagramColumns (Num Real below member pair succ column)
open Z2BM4.OrdinalChart (Code IsWellOrder InitialIso)
open Z2BM4.FiniteDiagramCode (Reads)
open Z2BM4.OrdinalTypes (OrdType typeOf Label)

/-! ## Arithmetic and orders -/

section Arith

variable {M : Structure.{0,0,0,0} sig} (hM : Theory.Models M Z2)
include hM

theorem below_of_le_of_below {a b c : Num M} (h : Model.le a b) (g : below b c) : below a c := by
  rcases (Z2BM4.DiagramColumns.below_succ hM a b).mp ((Model.le_iff_below_succ hM).mp h) with
    h | rfl
  · exact Z2BM4.DiagramPairing.below_trans hM h g
  · exact g

/-- A number is below its pair with a successor. -/
theorem below_pair_succ (k z : Num M) : below z (pair (succ k) z) := by
  have h := (Model.le_iff_below_succ hM).mp (Model.le_trans hM (Model.le_add_left hM z (succ k))
    (Model.le_trans hM (Model.le_mul_self hM _) (Model.le_add_right _ k)))
  rwa [← Model.add_succ hM] at h

/-- An entry of a word is below the word. -/
theorem reads_below {w k : Num M} (h : Reads w k) : below k w := by
  obtain ⟨T, level, hw, hv⟩ := h
  suffices ∀ level word, column T level word → below k word from this level w hw
  refine Arith.induction hM (.all (.imp (.mem (pr (.var 1) (.var 0)) 0) (.lt (.var 2) (.var 0))))
    (fun _ => k) (fun _ => T) _ (fun _ => Iff.rfl) ?_ ?_
  · intro word hword
    obtain ⟨head, tail, rfl, h | ⟨prior, hp, -⟩⟩ := hv _ word hword
    · subst h
      exact (Model.le_iff_below_succ hM).mp (Model.le_pair_left hM _ _)
    · exact absurd hp.symm (Model.succ_ne_zero hM prior)
  · intro x ih word hword
    obtain ⟨head, tail, rfl, h | ⟨prior, hp, hprior⟩⟩ := hv _ word hword
    · subst h
      exact (Model.le_iff_below_succ hM).mp (Model.le_pair_left hM _ _)
    · obtain rfl := Model.succ_inj hM hp
      exact Z2BM4.DiagramPairing.below_trans hM (ih tail hprior)
        ((Model.le_iff_below_succ hM).mp (Model.le_pair_right hM head tail))

/-- The pairs of points with isomorphic initial segments form a partial isomorphism. -/
theorem exists_isoRel {V V' : Code M} (wV : IsWellOrder V) (wV' : IsWellOrder V') :
    ∃ P : Real M, Transport.PIso V V' P ∧
      ∀ x y, column P x y ↔ member x V.field ∧ member y V'.field ∧ InitialIso V x V' y := by
  obtain ⟨P, hP⟩ := Arith.setOf hM
    (.ex (.ex (.and (.eq (.var 2) (pr (.var 1) (.var 0)))
      (.and (.mem (.var 1) 0) (.and (.mem (.var 0) 2) (initIsoF 0 1 2 3 (.var 1) (.var 0)))))))
    (fun _ => Z2BM4.DiagramColumns.zero M)
    (push V.field (push V.order (push V'.field (fun _ => V'.order))))
    (fun e => ∃ x y, e = pair x y ∧ member x V.field ∧ member y V'.field ∧ InitialIso V x V' y)
    (fun e => by
      simp only [Fm.holds, holds_initIsoF, Arith.Tm.val, push_zero, push_succ])
  have hcol : ∀ x y, column P x y ↔
      member x V.field ∧ member y V'.field ∧ InitialIso V x V' y := by
    intro x y
    show member (pair x y) P ↔ _
    rw [hP]
    constructor
    · rintro ⟨x', y', h, hx, hy, hi⟩
      obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM h
      exact ⟨hx, hy, hi⟩
    · rintro ⟨hx, hy, hi⟩
      exact ⟨x, y, rfl, hx, hy, hi⟩
  refine ⟨P, ⟨fun x y h => let ⟨hx, hy, _⟩ := (hcol x y).mp h; ⟨hx, hy⟩, ?_, ?_, ?_⟩, hcol⟩
  · intro x y z w hxy hzw
    obtain ⟨fx, fy, ixy⟩ := (hcol x y).mp hxy
    obtain ⟨fz, fw, izw⟩ := (hcol z w).mp hzw
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · subst h
      exact Z2BM4.OrdinalChart.point_unique hM wV' fy fw ixy izw
    · subst h
      exact Z2BM4.OrdinalChart.point_unique hM wV fx fz (ixy.symm hM) (izw.symm hM)
    · obtain ⟨q, hq, iq⟩ := izw.restrict hM wV.trans wV'.trans h
      obtain rfl := Z2BM4.OrdinalChart.point_unique hM wV' fy hq.1 ixy iq
      exact hq
    · obtain ⟨q, hq, iq⟩ := (izw.symm hM).restrict hM wV'.trans wV.trans h
      obtain rfl := Z2BM4.OrdinalChart.point_unique hM wV fx hq.1 (ixy.symm hM) iq
      exact hq
  · intro x y z hxy hzx
    obtain ⟨-, -, ixy⟩ := (hcol x y).mp hxy
    obtain ⟨q, hq, iq⟩ := ixy.restrict hM wV.trans wV'.trans hzx
    exact ⟨q, (hcol z q).mpr ⟨hzx.1, hq.1, iq⟩⟩
  · intro x y w hxy hwy
    obtain ⟨-, -, ixy⟩ := (hcol x y).mp hxy
    obtain ⟨q, hq, iq⟩ := (ixy.symm hM).restrict hM wV'.trans wV.trans hwy
    exact ⟨q, (hcol q w).mpr ⟨hq.1, hwy.1, iq.symm hM⟩⟩

/-- The values of an increasing function below `k + 1` are at most its value at `k`. -/
theorem bnd_last {V : Code M} {G : Real M} {k v : Num M} (hf : Supply.Func G)
    (hinc : Inc V G (succ k)) (hv : Val G k v) : Bnd V G (succ k) V v := by
  intro i hi
  rcases (Z2BM4.DiagramColumns.below_succ hM i k).mp hi with h | rfl
  · obtain ⟨a, b, ha, hb, hab⟩ :=
      hinc k ((Z2BM4.DiagramColumns.below_succ hM k k).mpr (.inr rfl)) i h
    obtain rfl := hf k b v hb hv
    exact ⟨a, ha, a, .inr hab, InitialIso.refl hM V a⟩
  · exact ⟨v, hv, v, .inl rfl, InitialIso.refl hM V v⟩

end Arith

/-! ## Names -/

section Names

variable {M : Structure.{0,0,0,0} sig₃} (hM : Theory.Models M (theory₃ 1))
local notation "M₂" => Reduct.reduct M

/-- The term `n` has a value of type `t`. -/
def Raw (VC : Cls M) (n : Num (Reduct.reduct M)) (t : OrdType (Reduct.reduct_models _ hM)) :
    Prop :=
  ∃ L : Label (Reduct.reduct M), typeOf _ L = t ∧ TopR VC n L.code L.point L.point

variable {T VC : Cls M} (hV : ∀ X, inCls X VC ↔ StageVal T VC X)
include hM hV

/-- A read of the class of values sees a member that satisfies its clause. -/
theorem topR_val {n x : Num M₂} {V : Code M₂} (h : TopR VC n V x x) :
    ∃ (X f o : Real M₂) (p : Num M₂), inCls X VC ∧ Enc X n ⟨f, o⟩ p p ∧
      IsWellOrder (Code.mk f o) ∧ member p f ∧ InitialIso V x ⟨f, o⟩ p := by
  obtain ⟨X, f, o, x', y', e, hX, -, -, -, i1, -⟩ := h
  obtain ⟨f₁, o₁, n₁, p₁, e₁, w₁, fp₁, -⟩ := (hV X).mp hX
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := enc_eq hM e e₁
  exact ⟨X, f, o, _, hX, e, w₁, fp₁, i1⟩

/-- Two reads of the value of the same term have the same type. -/
theorem topR_unique {n x y : Num M₂} {V V' : Code M₂} (h : TopR VC n V x x)
    (h' : TopR VC n V' y y) : InitialIso V x V' y := by
  have hM₂ := Reduct.reduct_models _ hM
  obtain ⟨X, f, o, p, hX, e, -, -, i⟩ := topR_val hM hV h
  obtain ⟨X', f', o', p', hX', e', -, -, i'⟩ := topR_val hM hV h'
  exact (i.trans hM₂ (val_unique hM hV n X X' f o f' o' p p' hX e hX' e')).trans hM₂ (i'.symm hM₂)

theorem raw_unique {n : Num M₂} {s t : OrdType (Reduct.reduct_models _ hM)}
    (hs : Raw hM VC n s) (ht : Raw hM VC n t) : s = t := by
  obtain ⟨L, rfl, hL⟩ := hs
  obtain ⟨L', rfl, hL'⟩ := ht
  exact (Z2BM4.OrdinalTypes.type_eq _).mpr (topR_unique hM hV hL hL')

omit hV in
theorem raw_iff {n : Num M₂} (L : Label M₂) :
    Raw hM VC n (typeOf _ L) ↔ TopR VC n L.code L.point L.point := by
  constructor
  · rintro ⟨L', hL', h⟩
    have i := (Z2BM4.OrdinalTypes.type_eq _).mp hL'
    exact topR_transfer hM h i i
  · exact fun h => ⟨L, rfl, h⟩

/-- The names, ordered by their types. -/
theorem exists_names : ∃ A : Z2BM4.FirstGap.Names M₂ (OrdType (Reduct.reduct_models _ hM))
      (Z2BM4.OrdinalTypes.lt _),
    (∀ t, A.named t ↔ ∃ n, Raw hM VC n t) ∧
    (∀ i j t, member i A.order.field → member j A.order.field → A.denotes i t →
      A.denotes j t → i = j) ∧
    Z2BM4.OrdinalTypes.NamesOnCharts _ A := by
  have hM₂ := Reduct.reduct_models _ hM
  let ν : Nat → Num M₂ := fun _ => Z2BM4.DiagramColumns.zero M₂
  let μ : Nat → Real M₂ := fun _ => Classical.choice (M.nonempty _)
  let ρ : Nat → Cls M := fun _ => VC
  -- the pairs of terms with the same type
  obtain ⟨same, hsame⟩ := Arith3.setOf hM
    (.ex (.ex (.and (.base (.eq (.var 2) (pr (.var 1) (.var 0)))) (.exS (.exS (.ex (
      .and (.base (woF 1 0)) (.and (.base (.mem (.var 0) 1))
        (.and (topRF 0 1 0 (.var 2) (.var 0) (.var 0)) (topRF 0 1 0 (.var 1) (.var 0) (.var 0)))))))))))
    (.matrix (by simp only [topRF, Fm3.CF, and_self])) ν μ ρ
    (fun e => ∃ i j, e = pair i j ∧ ∃ (f o : Real M₂) (p : Num M₂), IsWellOrder (Code.mk f o) ∧
      member p f ∧ TopR VC i ⟨f, o⟩ p p ∧ TopR VC j ⟨f, o⟩ p p)
    (fun e => by
      simp only [Fm3.holds, Fm.holds, holds_woF, holds_topRF, Arith.Tm.val, push_zero, push_succ]
      rfl)
  -- the pairs of terms whose types are in order
  obtain ⟨less, hless⟩ := Arith3.setOf hM
    (.ex (.ex (.and (.base (.eq (.var 2) (pr (.var 1) (.var 0)))) (.exS (.exS (.ex (.ex (
      .and (.base (woF 1 0)) (.and (.base (wltF 1 0 (.var 1) (.var 0)))
        (.and (topRF 0 1 0 (.var 3) (.var 1) (.var 1))
          (topRF 0 1 0 (.var 2) (.var 0) (.var 0))))))))))))
    (.matrix (by simp only [topRF, Fm3.CF, and_self])) ν μ ρ
    (fun e => ∃ i j, e = pair i j ∧ ∃ (f o : Real M₂) (p q : Num M₂), IsWellOrder (Code.mk f o) ∧
      (Code.mk f o).lt p q ∧ TopR VC i ⟨f, o⟩ p p ∧ TopR VC j ⟨f, o⟩ q q)
    (fun e => by
      simp only [Fm3.holds, Fm.holds, holds_woF, holds_wltF, holds_topRF, Arith.Tm.val, push_zero,
        push_succ]
      rfl)
  have col : ∀ {D : Real M₂} {Q : Num M₂ → Num M₂ → Prop},
      (∀ e, member e D ↔ ∃ i j, e = pair i j ∧ Q i j) → ∀ i j, column D i j ↔ Q i j := by
    intro D Q hD i j
    show member (pair i j) D ↔ _
    rw [hD]
    constructor
    · rintro ⟨i', j', h, hq⟩
      obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM₂ h
      exact hq
    · exact fun hq => ⟨i, j, rfl, hq⟩
  have same_iff : ∀ i j, column same i j ↔ ∃ t, Raw hM VC i t ∧ Raw hM VC j t := by
    intro i j
    rw [col hsame]
    constructor
    · rintro ⟨f, o, p, w, fp, hi, hj⟩
      exact ⟨typeOf _ ⟨⟨f, o⟩, w, p, fp⟩, ⟨_, rfl, hi⟩, ⟨_, rfl, hj⟩⟩
    · rintro ⟨t, ⟨L, rfl, hL⟩, hj⟩
      exact ⟨L.code.field, L.code.order, L.point, L.wellOrder, L.inField, hL,
        (raw_iff hM L).mp hj⟩
  have less_iff : ∀ {i j s t}, Raw hM VC i s → Raw hM VC j t →
      (column less i j ↔ Z2BM4.OrdinalTypes.lt _ s t) := by
    intro i j s t hs ht
    rw [col hless]
    obtain ⟨L, rfl, hL⟩ := hs
    obtain ⟨L', rfl, hL'⟩ := ht
    constructor
    · rintro ⟨f, o, p, q, w, hpq, hi, hj⟩
      have e1 : typeOf (Reduct.reduct_models _ hM) L =
          typeOf (Reduct.reduct_models _ hM) ⟨⟨f, o⟩, w, p, hpq.1⟩ :=
        (Z2BM4.OrdinalTypes.type_eq _).mpr (topR_unique hM hV hL hi)
      have e2 : typeOf (Reduct.reduct_models _ hM) L' =
          typeOf (Reduct.reduct_models _ hM) ⟨⟨f, o⟩, w, q, hpq.2.1⟩ :=
        (Z2BM4.OrdinalTypes.type_eq _).mpr (topR_unique hM hV hL' hj)
      rw [e1, e2]
      exact (Z2BM4.OrdinalTypes.points_compare _ _ w hpq.1 hpq.2.1).mp hpq
    · rintro ⟨r, hr, ir⟩
      exact ⟨L'.code.field, L'.code.order, r, L'.point, L'.wellOrder, hr,
        topR_transfer hM hL ir ir, hL'⟩
  obtain ⟨A, hden, hnamed, hsep, -⟩ := Z2BM4.FirstGap.canonicalNames hM₂ (Raw hM VC)
    (fun hs ht => raw_unique hM hV hs ht) same less same_iff less_iff
  refine ⟨A, hnamed, fun i j t hi hj h1 h2 => hsep i j t hi hj (hden ▸ h1) (hden ▸ h2),
    fun W wo => ?_⟩
  obtain ⟨G, hG⟩ := Arith3.setOf hM
    (.ex (.ex (.and (.base (.eq (.var 2) (pr (.var 1) (.var 0))))
      (.and (.base (.mem (.var 0) 2)) (topRF 0 0 1 (.var 0) (.var 1) (.var 1))))))
    (.matrix (by simp only [topRF, Fm3.CF, and_self])) ν
    (push W.field (push W.order (fun _ => A.order.field))) ρ
    (fun e => ∃ i n, e = pair i n ∧ (member n A.order.field ∧ TopR VC n W i i))
    (fun e => by
      simp only [Fm3.holds, Fm.holds, holds_topRF, Arith.Tm.val, push_zero, push_succ]
      rfl)
  refine ⟨G, fun i fi n => ?_⟩
  rw [col hG, hden, raw_iff hM]

/-- The first gap of the names: the least unnamed type `a`, and either every name
is below `a` (case (a)), or there is a least name `b` above `a` (case (b)). -/
theorem gap : ∃ a : OrdType (Reduct.reduct_models _ hM), (¬ ∃ n, Raw hM VC n a) ∧
    (∀ t, Z2BM4.OrdinalTypes.lt _ t a → ∃ n, Raw hM VC n t) ∧
    ((∀ t, (∃ n, Raw hM VC n t) → Z2BM4.OrdinalTypes.lt _ t a) ∨
      ∃ b, (∃ n, Raw hM VC n b) ∧ Z2BM4.OrdinalTypes.lt _ a b ∧
        ∀ t, Z2BM4.OrdinalTypes.lt _ t b → (∃ n, Raw hM VC n t) →
          Z2BM4.OrdinalTypes.lt _ t a) := by
  obtain ⟨A, hnamed, hsep, graphs⟩ := exists_names hM hV
  obtain ⟨a, hna, hbelow, hcase⟩ :=
    Z2BM4.OrdinalTypes.gapEndpoints (Reduct.reduct_models _ hM) A graphs hsep
  refine ⟨a, fun h => hna ((hnamed a).mpr h), fun t ht => (hnamed t).mp (hbelow t ht), ?_⟩
  rcases hcase with h | ⟨b, hb, hab, h⟩
  · exact .inl fun t ht => (h t).mp ((hnamed t).mpr ht)
  · exact .inr ⟨b, (hnamed b).mp hb, hab, fun t htb ht => (h t htb).mp ((hnamed t).mpr ht)⟩

end Names

/-! ## Values exist -/

section Exist

variable {M : Structure.{0,0,0,0} sig₃} (hM : Theory.Models M (theory₃ 1))
local notation "M₂" => Reduct.reduct M
variable {T VC : Cls M} (hV : ∀ X, inCls X VC ↔ StageVal T VC X)
include hM hV

/-- A point that satisfies the clause of `n` is the value of `n`. -/
theorem topR_of_clause {n p : Num M₂} {V : Code M₂} (wV : IsWellOrder V) (fp : member p V.field)
    (c : Clause VC T n V p) : TopR VC n V p p := by
  obtain ⟨X, ex⟩ := exists_enc (Reduct.reduct_models _ hM) n V p p
  have hX : inCls X VC := (hV X).mpr ⟨V.field, V.order, n, p, ex, wV, fp, c⟩
  exact ⟨X, V.field, V.order, p, p, ex, hX, wV, fp, fp,
    InitialIso.refl (Reduct.reduct_models _ hM) V p, InitialIso.refl (Reduct.reduct_models _ hM) V p⟩

/-- The term `h_κ(q, w)` of tag 1 has a value at most any point where a witness
exists. -/
theorem val_winK {size al cut nl w x : Num M₂} {V : Code M₂} (wV : IsWellOrder V)
    (fx : member x V.field)
    (h : WinK VC T (pair (numV 1) (pair (query size al cut nl) w)) w size al cut nl V x) :
    ∃ p, (p = x ∨ V.lt p x) ∧ member p V.field ∧
      TopR VC (pair (numV 1) (pair (query size al cut nl) w)) V p p ∧
      WinK VC T (pair (numV 1) (pair (query size al cut nl) w)) w size al cut nl V p := by
  obtain ⟨P, hP⟩ := Arith3.setOf hM
    (.and (.base (.mem (.var 0) 0))
      (winKF 0 1 0 1 (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 0)))
    (.matrix (by simp only [winKF, parOKF, valRgF, needsTopF, topRF, Fm3.CF, and_self]))
    (push (pair (numV 1) (pair (query size al cut nl) w)) (push w (push size (push al
      (push cut (fun _ => nl))))))
    (push V.field (fun _ => V.order)) (push VC (fun _ => T))
    (fun d => member d V.field ∧
      WinK VC T (pair (numV 1) (pair (query size al cut nl) w)) w size al cut nl V d)
    (fun d => by
      simp only [Fm3.holds, Fm.holds, holds_winKF hM, Arith.Tm.val, push_zero, push_succ])
  obtain ⟨p, fp, hp, hmin⟩ := wV.minimum P ⟨x, fx, (hP x).mpr ⟨fx, h⟩⟩
  have hwin := ((hP p).mp hp).2
  refine ⟨p, ?_, fp, topR_of_clause hM hV wV fp (.inl ⟨size, al, cut, nl, w, rfl, hwin,
    fun d hd hwd => hmin d hd ((hP d).mpr ⟨hd.1, hwd⟩)⟩), hwin⟩
  rcases wV.compare p x fp fx with e | lt | gt
  · exact .inl e
  · exact .inr lt
  · exact (hmin x gt ((hP x).mpr ⟨fx, h⟩)).elim

/-- The term `h_s(q, w)` of tag 2 has a value at most any point where a witness
exists. -/
theorem val_winS {s size al cut nl w x : Num M₂} {V : Code M₂} (wV : IsWellOrder V)
    (fx : member x V.field)
    (h : WinS VC (pair (numV 2) (pair s (pair (query size al cut nl) w))) s w size al cut nl V x) :
    ∃ p, (p = x ∨ V.lt p x) ∧ member p V.field ∧
      TopR VC (pair (numV 2) (pair s (pair (query size al cut nl) w))) V p p ∧
      WinS VC (pair (numV 2) (pair s (pair (query size al cut nl) w))) s w size al cut nl V p := by
  obtain ⟨P, hP⟩ := Arith3.setOf hM
    (.and (.base (.mem (.var 0) 0))
      (winSF 0 0 1 (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 0)))
    (.matrix (by simp only [winSF, parOKF, valRgF, topRF, Fm3.CF, and_self]))
    (push (pair (numV 2) (pair s (pair (query size al cut nl) w))) (push s (push w (push size
      (push al (push cut (fun _ => nl)))))))
    (push V.field (fun _ => V.order)) (push VC (fun _ => T))
    (fun d => member d V.field ∧
      WinS VC (pair (numV 2) (pair s (pair (query size al cut nl) w))) s w size al cut nl V d)
    (fun d => by
      simp only [Fm3.holds, Fm.holds, holds_winSF hM, Arith.Tm.val, push_zero, push_succ])
  obtain ⟨p, fp, hp, hmin⟩ := wV.minimum P ⟨x, fx, (hP x).mpr ⟨fx, h⟩⟩
  have hwin := ((hP p).mp hp).2
  refine ⟨p, ?_, fp, topR_of_clause hM hV wV fp (.inr (.inl ⟨s, size, al, cut, nl, w, rfl, hwin,
    fun d hd hwd => hmin d hd ((hP d).mpr ⟨hd.1, hwd⟩)⟩)), hwin⟩
  rcases wV.compare p x fp fx with e | lt | gt
  · exact .inl e
  · exact .inr lt
  · exact (hmin x gt ((hP x).mpr ⟨fx, h⟩)).elim

/-- The term `next_κ(t)` of tag 3 has a value at most any good point above the
value of `t`. -/
theorem val_goodK {t g x : Num M₂} {V : Code M₂} (wV : IsWellOrder V)
    (hg : TopR VC t V g g) (hgx : V.lt g x) (hx : GoodK T V x) :
    ∃ p, V.lt g p ∧ (p = x ∨ V.lt p x) ∧ GoodK T V p ∧ TopR VC (pair (numV 3) t) V p p := by
  have hM₂ := Reduct.reduct_models _ hM
  obtain ⟨P, hP⟩ := Arith3.setOf hM
    (.and (.base (wltF 0 1 (.var 1) (.var 0))) (goodKF 1 0 1 (.var 0)))
    (.matrix (by simp only [goodKF, topRF, Fm3.CF, and_self]))
    (push g (fun _ => g)) (push V.field (fun _ => V.order)) (push VC (fun _ => T))
    (fun d => V.lt g d ∧ GoodK T V d)
    (fun d => by
      simp only [Fm3.holds, Fm.holds, holds_wltF, holds_goodKF, Arith.Tm.val, push_zero, push_succ])
  obtain ⟨p, fp, hp, hmin⟩ := wV.minimum P ⟨x, hgx.2.1, (hP x).mpr ⟨hgx, hx⟩⟩
  obtain ⟨hgp, hgood⟩ := (hP p).mp hp
  refine ⟨p, hgp, ?_, hgood, topR_of_clause hM hV wV fp (.inr (.inr (.inl ⟨t, rfl, g,
    ⟨below_pair_succ hM₂ (numV 2) t, hg⟩, hgp, hgood,
    fun d hgd hdp hd => hmin d hdp ((hP d).mpr ⟨hgd, hd⟩)⟩)))⟩
  rcases wV.compare p x fp hgx.2.1 with e | lt | gt
  · exact .inl e
  · exact .inr lt
  · exact (hmin x gt ((hP x).mpr ⟨hgx, hx⟩)).elim

/-- The term `next_s(t)` of tag 4 has a value at most any good point above the
value of `t`. -/
theorem val_goodS {s t g x : Num M₂} {V : Code M₂} (wV : IsWellOrder V)
    (hg : TopR VC t V g g) (hgx : V.lt g x) (hx : GoodS VC (pair (numV 4) (pair s t)) s V x) :
    ∃ p, V.lt g p ∧ (p = x ∨ V.lt p x) ∧ GoodS VC (pair (numV 4) (pair s t)) s V p ∧
      TopR VC (pair (numV 4) (pair s t)) V p p := by
  have hM₂ := Reduct.reduct_models _ hM
  obtain ⟨P, hP⟩ := Arith3.setOf hM
    (.and (.base (wltF 0 1 (.var 3) (.var 0))) (goodSF 0 0 1 (.var 1) (.var 2) (.var 0)))
    (.matrix (by simp only [goodSF, valRgF, topRF, Fm3.CF, and_self]))
    (push (pair (numV 4) (pair s t)) (push s (fun _ => g))) (push V.field (fun _ => V.order))
    (push VC (fun _ => T))
    (fun d => V.lt g d ∧ GoodS VC (pair (numV 4) (pair s t)) s V d)
    (fun d => by
      simp only [Fm3.holds, Fm.holds, holds_wltF, holds_goodSF hM, Arith.Tm.val, push_zero,
        push_succ])
  obtain ⟨p, fp, hp, hmin⟩ := wV.minimum P ⟨x, hgx.2.1, (hP x).mpr ⟨hgx, hx⟩⟩
  obtain ⟨hgp, hgood⟩ := (hP p).mp hp
  refine ⟨p, hgp, ?_, hgood, topR_of_clause hM hV wV fp (.inr (.inr (.inr ⟨s, t, rfl, g,
    ⟨below_of_le_of_below hM₂ (Model.le_pair_right hM₂ s t) (below_pair_succ hM₂ (numV 3) _), hg⟩,
    hgp, hgood, fun d hgd hdp hd => hmin d hdp ((hP d).mpr ⟨hgd, hd⟩)⟩)))⟩
  rcases wV.compare p x fp hgx.2.1 with e | lt | gt
  · exact .inl e
  · exact .inr lt
  · exact (hmin x gt ((hP x).mpr ⟨hgx, hx⟩)).elim

end Exist

end OneYBounds.Names

import OneYBounds.Sound
import OneYBounds.MinForm

/-!
# The minimum argument

In a model `M` of `Z2` with sets `S` satisfying the supply sentence, every
nonempty set `X` of numbers has a minimal element for the order `P` of
`Tree.Ord` (`minimum`, docs/task.md 1-3-4-3-2).

Suppose `X` has no minimal element.

1. `X` contains only nodes: the least non-node of `X` would be minimal.
2. The root is on the leftmost path of `X` (`MinForm.PathNode`), and every node
   on the path has a child on the path (`path_child`): its first entry is the
   least entry at that position of the elements of `X` that properly extend the
   node, and its code is the least code of its list.
3. Let `Y` be the set of the last labels of the representations of the last
   diagrams of the nodes on the path other than the root (`MinForm.YSet`). The
   chain of (S4) represents the diagram of the child of the root, so `Y` is
   nonempty (`y_nonempty`). The child of a node is a step accepted by the
   checker, so soundness gives every element of `Y` a smaller element of `Y`
   (`y_step`). This contradicts (S1).
-/

namespace OneYBounds.Minimum

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Arith (Tm Fm push)
open Form Check Supply SoundForm Tree MinForm
open Z2BM4.DiagramColumns (Num Real below member pair succ zero)

variable {M : Structure.{0,0,0,0} sig} (hM : Theory.Models M Z2)
include hM

/-! ## Lists in the model -/

section Lists

theorem below_self_succ (i : Num M) : below i (succ i) :=
  (Z2BM4.DiagramColumns.below_succ hM i i).mpr (.inr rfl)

theorem zero_below_succ (k : Num M) : below (zero M) (succ k) :=
  ⟨k, Model.zero_add hM (succ k)⟩

theorem pair_zero : pair (zero M) (zero M) = zero M := by
  change Model.add (Model.mul (Model.add (zero M) (zero M)) (Model.add (zero M) (zero M)))
    (zero M) = zero M
  rw [Model.add_zero hM, Model.add_zero hM]
  exact (hM _ .mulZero : ∀ x : Num M, Model.mul x (zero M) = zero M) _

theorem len_zero : Len (zero M) (zero M) := ⟨zero M, (pair_zero hM).symm⟩

theorem node_zero : Node (zero M) :=
  ⟨zero M, len_zero hM, fun i hi => absurd hi (Z2BM4.DiagramColumns.below_zero hM i),
    fun y hy => absurd hy (Z2BM4.DiagramColumns.below_zero hM y)⟩

omit hM in
theorem same_symm {x y : Num M} (h : Same x y) : Same y x := by
  obtain ⟨n, hx, hy, ha⟩ := h
  exact ⟨n, hy, hx, fun i hi => let ⟨v, h1, h2⟩ := ha i hi; ⟨v, h2, h1⟩⟩

theorem same_trans {x y z : Num M} (h1 : Same x y) (h2 : Same y z) : Same x z := by
  obtain ⟨n, hx, hy, ha⟩ := h1
  obtain ⟨n', hy', hz, hb⟩ := h2
  obtain rfl := len_unique hM hy hy'
  refine ⟨n, hx, hz, fun i hi => ?_⟩
  obtain ⟨v, h3, h4⟩ := ha i hi
  obtain ⟨w, h5, h6⟩ := hb i hi
  exact ⟨w, at_unique hM h4 h5 ▸ h3, h6⟩

theorem node_unique {x y : Num M} (hx : Node x) (hy : Node y) (h : Same x y) : x = y := by
  obtain ⟨-, -, -, hxm⟩ := hx
  obtain ⟨-, -, -, hym⟩ := hy
  rcases Z2BM4.DiagramPairing.below_trichotomy hM x y with hlt | heq | hgt
  · exact absurd h (hym x hlt)
  · exact heq
  · exact absurd (same_symm h) (hxm y hgt)

theorem node_at {x n i : Num M} (hx : Node x) (hn : Len x n) (hi : below i n) :
    ∃ e, At x i e := by
  obtain ⟨n', hn', hl, -⟩ := hx
  obtain rfl := len_unique hM hn hn'
  obtain ⟨e, he, -⟩ := hl i hi
  exact ⟨e, he⟩

theorem link_transfer {x y i : Num M} (h : ∀ j v, below j (succ i) → At x j v → At y j v)
    (hl : Link x i) : Link y i := by
  obtain ⟨e, he, d, c, rfl, hd, h0 | ⟨j, hj, hji, e', he', d', c', rfl, hacc⟩⟩ := hl
  · exact ⟨_, h i _ (below_self_succ hM i) he, d, c, rfl, hd, .inl h0⟩
  · exact ⟨_, h i _ (below_self_succ hM i) he, d, c, rfl, hd, .inr ⟨j, hj, hji, _,
      h j _ (Z2BM4.DiagramPairing.below_trans hM hj (below_self_succ hM i)) he', d', c', rfl, hacc⟩⟩

theorem at_pair {n b i v : Num M} : At (pair n b) i v ↔ Ent b i v := by
  constructor
  · rintro ⟨n', b', e, h⟩
    obtain ⟨-, rfl⟩ := Sound.pinj hM e
    exact h
  · intro h
    exact ⟨n, b, rfl, h⟩

end Lists

/-! ## The leftmost path -/

section Path

variable {X : Real M} (hnodes : ∀ x, member x X → Node x)
  (noMin : ∀ x, member x X → ∃ y, Ord y x ∧ member y X)
include hnodes noMin

/-- A node on the leftmost path has a child on the path. -/
theorem path_child {σ m : Num M} (hσ : PathNode X σ) (hm : Len σ m) :
    ∃ τ, PathNode X τ ∧ Len τ (succ m) ∧ ∀ i v, below i m → At σ i v → At τ i v := by
  obtain ⟨hσn, ⟨x, hx, hext⟩, hleft⟩ := hσ
  -- an element of `X` properly extends `σ`
  have hpe : ∃ x, member x X ∧ PExt x σ := by
    rcases hext with hs | hp
    · obtain rfl := node_unique hM (hnodes x hx) hσn hs
      obtain ⟨y, hy, hyX⟩ := noMin x hx
      refine ⟨y, hyX, ?_⟩
      rcases hy with ⟨hny, -, -⟩ | ⟨hny, -⟩ | ⟨-, -, hp | hl⟩
      · exact absurd (hnodes y hyX) hny
      · exact absurd (hnodes y hyX) hny
      · exact hp
      · exact absurd hl (hleft y hyX)
    · exact ⟨x, hx, hp⟩
  obtain ⟨x₁, hx₁, n₁, m₁, hl₁, hm₁, hlt₁, hag₁⟩ := hpe
  obtain rfl := len_unique hM hm hm₁
  obtain ⟨e₁, he₁⟩ := node_at hM (hnodes x₁ hx₁) hl₁ hlt₁
  -- the least entry at `m`
  obtain ⟨e₀, ⟨x₀, hx₀, hpe₀, he₀⟩, hmin⟩ := Arith.least hM (entF 0 (.var 1) (.var 2))
    (push σ (push m (fun _ => zero M))) (fun _ => X)
    (fun e => ∃ x, member x X ∧ PExt x σ ∧ At x m e) (fun _ => holds_entF hM 0 (.var 1) (.var 2))
    ⟨e₁, x₁, hx₁, ⟨n₁, m, hl₁, hm, hlt₁, hag₁⟩, he₁⟩
  obtain ⟨n₀, m', hl₀, hm', hlt₀, hag₀⟩ := hpe₀
  obtain rfl := len_unique hM hm hm'
  obtain ⟨b₀, rfl⟩ := hl₀
  have aty : ∀ i v, At (pair (succ m) b₀) i v ↔ At (pair n₀ b₀) i v := fun _ _ =>
    (at_pair hM).trans (at_pair hM).symm
  have hsm : ∀ i, below i (succ m) → below i n₀ := fun _ hi => Sound.below_of_le_below hM hi hlt₀
  -- the least code `τ` of the list of the first `m + 1` entries of `x₀`
  have hyself : Same (pair (succ m) b₀) (pair (succ m) b₀) := by
    refine ⟨succ m, ⟨b₀, rfl⟩, ⟨b₀, rfl⟩, fun i hi => ?_⟩
    obtain ⟨v, hv⟩ := node_at hM (hnodes _ hx₀) ⟨b₀, rfl⟩ (hsm i hi)
    exact ⟨v, (aty i v).mpr hv, (aty i v).mpr hv⟩
  obtain ⟨τ, hτy, hτmin⟩ := Arith.least hM (same (.var 0) (.var 1))
    (push (pair (succ m) b₀) (fun _ => zero M)) (fun _ => X)
    (fun t => Same t (pair (succ m) b₀)) (fun _ => holds_same hM (.var 0) (.var 1) _ _)
    ⟨_, hyself⟩
  have ⟨k, hτk, ⟨b', hb'⟩, hagτ⟩ := hτy
  obtain ⟨rfl, -⟩ := Sound.pinj hM hb'
  have atτ : ∀ i v, below i (succ m) → (At τ i v ↔ At (pair n₀ b₀) i v) := by
    intro i v hi
    obtain ⟨v', h1, h2⟩ := hagτ i hi
    rw [← aty]
    constructor
    · intro h
      rw [at_unique hM h h1]
      exact h2
    · intro h
      rw [at_unique hM h h2]
      exact h1
  have hτnode : Node τ := by
    refine ⟨succ m, hτk, fun i hi => ?_, fun t ht hs => hτmin t ht (same_trans hM hs hτy)⟩
    obtain ⟨n', hn', hlinks, -⟩ := hnodes _ hx₀
    obtain rfl := len_unique hM ⟨b₀, rfl⟩ hn'
    exact link_transfer hM (fun j v hj hv => (atτ j v (Sound.below_of_le_below hM hj hi)).mpr hv)
      (hlinks i (hsm i hi))
  have hτσ : ∀ i v, below i m → At σ i v → At τ i v := by
    intro i v hi hv
    obtain ⟨w, h1, h2⟩ := hag₀ i hi
    rw [at_unique hM hv h2]
    exact (atτ i w (Z2BM4.DiagramPairing.below_trans hM hi (below_self_succ hM m))).mpr h1
  have hστ : ∀ i v, below i m → At τ i v → At σ i v := by
    intro i v hi hv
    obtain ⟨w, -, h2⟩ := hag₀ i hi
    rw [at_unique hM hv (hτσ i w hi h2)]
    exact h2
  have agree_down : ∀ x i, (∀ j, below j i → below j m) → Agree x τ i → Agree x σ i := by
    intro x i hij hag j hj
    obtain ⟨v, h1, h2⟩ := hag j hj
    exact ⟨v, h1, hστ j v (hij j hj) h2⟩
  -- `x₀` extends `τ`
  have hagx : Agree (pair n₀ b₀) τ (succ m) := by
    intro i hi
    obtain ⟨v, hv⟩ := node_at hM (hnodes _ hx₀) ⟨b₀, rfl⟩ (hsm i hi)
    exact ⟨v, hv, (atτ i v hi).mpr hv⟩
  have hext₀ : Ext (pair n₀ b₀) τ := by
    rcases Z2BM4.DiagramPairing.below_trichotomy hM (succ m) n₀ with h | h | h
    · exact .inr ⟨n₀, succ m, ⟨b₀, rfl⟩, hτk, h, hagx⟩
    · exact .inl ⟨n₀, ⟨b₀, rfl⟩, h ▸ hτk, h ▸ hagx⟩
    · rcases (Z2BM4.DiagramColumns.below_succ hM n₀ m).mp h with h | rfl
      · exact absurd (Z2BM4.DiagramPairing.below_trans hM hlt₀ h)
          (Z2BM4.DiagramPairing.below_irrefl hM m)
      · exact absurd hlt₀ (Z2BM4.DiagramPairing.below_irrefl hM _)
  -- no element of `X` lies to the left of `τ`
  have hnoleft : ∀ x, member x X → ¬ Left x τ := by
    rintro x hxX ⟨n, k', hxn, hτk', i, hin, hik, hag, a, hxa, b, hτb, hab⟩
    obtain rfl := len_unique hM hτk hτk'
    rcases (Z2BM4.DiagramColumns.below_succ hM i m).mp hik with hi | rfl
    · exact hleft x hxX ⟨n, m, hxn, hm, i, hin, hi, agree_down x i
        (fun j hj => Z2BM4.DiagramPairing.below_trans hM hj hi) hag, a, hxa, b, hστ i b hi hτb, hab⟩
    · have hb : b = e₀ := at_unique hM ((atτ i b (below_self_succ hM i)).mp hτb) he₀
      subst hb
      exact hmin a hab ⟨x, hxX, ⟨n, i, hxn, hm, hin, agree_down x i (fun _ h => h) hag⟩, hxa⟩
  exact ⟨τ, ⟨hτnode, ⟨_, hx₀, hext₀⟩, hnoleft⟩, hτk, fun i v hi hv => hτσ i v hi hv⟩

end Path

/-! ## Representations -/

section Reps

variable {S : Data M}

/-- The chain of (S4) for the layers below `bd` represents every valid diagram
whose atoms have layers below `bd`. -/
theorem rep_chain {bd : Num M} (hc : Chain S bd) {d : Num M} (hd : Diag d) (hl : LayDiag d bd) :
    Rep S d S.ch := by
  obtain ⟨size, al, rfl, -, n, hn, hav⟩ := hd
  obtain ⟨size', al', h, n', hn', hlay⟩ := hl
  obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM h
  obtain rfl := len_unique hM hn hn'
  obtain ⟨hf, htot, hlt, hR⟩ := hc
  refine ⟨size, al, rfl, hf, fun i _ => htot i, fun j _ i hij => ?_, n, hn, fun idx hidx => ?_⟩
  · obtain ⟨a, ha, -⟩ := htot i
    obtain ⟨b, hb, -⟩ := htot j
    exact ⟨a, b, ha, hb, hlt j i a b hij ha hb⟩
  · obtain ⟨e, he, l, r, p, c, rfl, hrp, hpc, -⟩ := hav idx hidx
    obtain ⟨e', he', l', r', p', c', h', hl'⟩ := hlay idx hidx
    obtain rfl := at_unique hM he he'
    obtain ⟨rfl, -⟩ := Z2BM4.DiagramPairing.injective hM h'
    obtain ⟨a, ha, -⟩ := htot r
    obtain ⟨b, hb, -⟩ := htot p
    obtain ⟨cc, hcc, -⟩ := htot c
    exact ⟨_, he, l, r, p, c, rfl, a, b, cc, ha, hb, hcc,
      hR l r p c a b cc hl' hrp hpc ha hb hcc⟩

/-- The atoms of a valid diagram `d` have layers below `d + 1`. -/
theorem layDiag_succ {d : Num M} (hd : Diag d) : LayDiag d (succ d) := by
  obtain ⟨size, al, rfl, -, n, hn, hav⟩ := hd
  refine ⟨size, al, rfl, n, hn, fun i hi => ?_⟩
  obtain ⟨e, he, l, r, p, c, rfl, -⟩ := hav i hi
  refine ⟨_, he, l, r, p, c, rfl, (Model.le_iff_below_succ hM).mp ?_⟩
  exact Model.le_trans hM (Model.le_pair_left hM l _) (Model.le_trans hM (le_of_at hM he)
    (Model.le_pair_right hM size al))

theorem last_exists {d : Num M} {G : Real M} (hd : Diag d) (hG : Rep S d G) :
    ∃ a, Last d G a := by
  obtain ⟨size, al, rfl, h0, -⟩ := hd
  rcases Model.zero_or_succ hM size with rfl | ⟨s, rfl⟩
  · exact absurd h0 (Z2BM4.DiagramPairing.below_irrefl hM _)
  · obtain ⟨v, hv, -⟩ := Sound.rep_total hM hG s (below_self_succ hM s)
    exact ⟨v, succ s, al, rfl, s, rfl, hv⟩

theorem last_unique {d : Num M} {G : Real M} {a a' : Num M} (hG : Rep S d G)
    (ha : Last d G a) (ha' : Last d G a') : a = a' := by
  obtain ⟨size, al, rfl, s, rfl, hv⟩ := ha
  obtain ⟨size', al', e, s', es, hv'⟩ := ha'
  obtain ⟨e1, -⟩ := Sound.pinj hM e
  have : s' = s := Model.succ_inj hM (es.trans e1.symm)
  subst this
  exact Sound.rep_func hG _ _ _ hv hv'

theorem last_inA {d : Num M} {G : Real M} {a : Num M} (hG : Rep S d G) (ha : Last d G a) :
    S.InA a := by
  obtain ⟨size, al, rfl, s, rfl, hv⟩ := ha
  obtain ⟨v, hv', hA⟩ := Sound.rep_total hM hG s (below_self_succ hM s)
  rw [Sound.rep_func hG _ _ _ hv hv']
  exact hA

theorem yset_inA {X : Real M} {a : Num M} (ha : YSet S X a) : S.InA a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, G, hG, hl⟩ := ha
  exact last_inA hM hG hl

end Reps

/-! ## The set `Y` -/

section Root

variable {X : Real M} (hnodes : ∀ x, member x X → Node x)
  (noMin : ∀ x, member x X → ∃ y, Ord y x ∧ member y X)
include hnodes noMin

/-- The child of the root on the leftmost path. -/
theorem root_child (hX : ∃ x, member x X) :
    ∃ τ, PathNode X τ ∧ Len τ (succ (zero M)) := by
  have hroot : PathNode X (zero M) := by
    obtain ⟨x, hx⟩ := hX
    refine ⟨node_zero hM, ⟨x, hx, ?_⟩, fun y _ hl => ?_⟩
    · obtain ⟨n, hn, -⟩ := hnodes x hx
      rcases Model.zero_or_succ hM n with rfl | ⟨k, rfl⟩
      · exact .inl ⟨zero M, hn, len_zero hM,
          fun i hi => absurd hi (Z2BM4.DiagramColumns.below_zero hM i)⟩
      · exact .inr ⟨succ k, zero M, hn, len_zero hM, zero_below_succ hM k,
          fun i hi => absurd hi (Z2BM4.DiagramColumns.below_zero hM i)⟩
    · obtain ⟨n, k, -, hk, i, -, hik, -⟩ := hl
      obtain rfl := len_unique hM (len_zero hM) hk
      exact Z2BM4.DiagramColumns.below_zero hM i hik
  obtain ⟨τ, hτ, hτ1, -⟩ := path_child hM hnodes noMin hroot (len_zero hM)
  exact ⟨τ, hτ, hτ1⟩

end Root

/-- `Y` is nonempty when the chain represents the diagram of the child `τ` of
the root. -/
theorem y_nonempty {S : Data M} {X : Real M} {τ e d c : Num M} (hτ : PathNode X τ)
    (hτ1 : Len τ (succ (zero M))) (he : At τ (zero M) e) (hed : e = pair d c) (hd : Diag d)
    (hG : Rep S d S.ch) : ∃ a, YSet S X a := by
  obtain ⟨a, ha⟩ := last_exists hM hd hG
  exact ⟨a, τ, hτ, zero M, hτ1, e, he, d, c, hed, S.ch, hG, ha⟩

/-- An element that extends a list of length `1` has its entry. -/
theorem at_of_ext {x τ e : Num M} (hτ1 : Len τ (succ (zero M))) (he : At τ (zero M) e)
    (h : Same x τ ∨ PExt x τ) : At x (zero M) e := by
  have ag : ∀ m, Len τ m → Agree x τ m → At x (zero M) e := by
    intro m hm hag
    obtain rfl := len_unique hM hτ1 hm
    obtain ⟨v, hxv, hτv⟩ := hag (zero M) (zero_below_succ hM _)
    obtain rfl := at_unique hM he hτv
    exact hxv
  rcases h with ⟨n, -, hn, hag⟩ | ⟨n, m, -, hm, -, hag⟩
  · exact ag n hn hag
  · exact ag m hm hag

section Y

variable {S : Data M} {bd : Num M} (hS : Supply.Holds S bd) {X : Real M}
  (hnodes : ∀ x, member x X → Node x) (noMin : ∀ x, member x X → ∃ y, Ord y x ∧ member y X)
include hS hnodes noMin

/-- Every element of `Y` has a smaller element of `Y`. -/
theorem y_step {a : Num M} (ha : YSet S X a) : ∃ a', YSet S X a' ∧ S.Lt a' a := by
  obtain ⟨σ, hσ, m, hm, e, he, d, c, rfl, G, hG, hlast⟩ := ha
  obtain ⟨τ, hτ, hτm, hτσ⟩ := path_child hM hnodes noMin hσ hm
  obtain ⟨n, hn, hlinks, -⟩ := hτ.1
  obtain rfl := len_unique hM hτm hn
  obtain ⟨e', he', d', c', rfl, -, h0 | ⟨j, -, hji, e'', he'', d'', c'', rfl, hacc⟩⟩ :=
    hlinks (succ m) (below_self_succ hM _)
  · exact absurd h0.1 (Model.succ_ne_zero hM m)
  · obtain rfl := (Model.succ_inj hM hji).symm
    have hj := at_unique hM he'' (hτσ m _ (below_self_succ hM m) he)
    obtain ⟨rfl, rfl⟩ := Sound.pinj hM hj
    obtain ⟨G', hG', a₀, a', hl₀, hl', hlt⟩ := Sound.sound hM hS hacc hG
    rw [last_unique hM hG hl₀ hlast] at hlt
    exact ⟨a', ⟨τ, hτ, succ m, hτm, _, he', d', c', rfl, G', hG', hl'⟩, hlt⟩

end Y

/-- Lemma A' in a model (docs/task.md 1-3-4-3): every nonempty set of numbers has a
minimal element for the order `P`, when the first diagram of each node of the set
has a chain of (S4) for its layers. -/
theorem minimum (X : Real M) (hX : ∃ x, member x X)
    (hsup : ∀ x, member x X → Node x → ∀ e d c, At x (zero M) e → e = pair d c → Diag d →
      ∃ (S : Data M) (bd : Num M), Supply.Holds S bd ∧ LayDiag d bd) :
    ∃ x, member x X ∧ ∀ y, Ord y x → ¬ member y X := by
  refine Classical.byContradiction fun hcon => ?_
  have noMin : ∀ x, member x X → ∃ y, Ord y x ∧ member y X := fun x hx =>
    Classical.byContradiction fun h => hcon ⟨x, hx, fun y hy hyX => h ⟨y, hy, hyX⟩⟩
  have hnodes : ∀ x, member x X → Node x := by
    intro x hx
    refine Classical.byContradiction fun hn => ?_
    obtain ⟨x₀, ⟨hx₀, hn₀⟩, hmin⟩ := Arith.least hM (nnF 0) (fun _ => zero M) (fun _ => X)
      (fun x => member x X ∧ ¬ Node x) (fun _ => holds_nnF hM 0) ⟨x, hx, hn⟩
    obtain ⟨y, hy, hyX⟩ := noMin x₀ hx₀
    rcases hy with ⟨hny, -, hlt⟩ | ⟨-, h⟩ | ⟨-, h, -⟩
    · exact hmin y hlt ⟨hyX, hny⟩
    · exact hn₀ h
    · exact hn₀ h
  -- the first diagram of the leftmost path, and the supply for its layers
  obtain ⟨τ, hτ, hτ1⟩ := root_child hM hnodes noMin hX
  obtain ⟨n, hn, hlinks, -⟩ := hτ.1
  obtain rfl := len_unique hM hτ1 hn
  obtain ⟨e, he, d, c, rfl, hd, -⟩ := hlinks (zero M) (zero_below_succ hM _)
  obtain ⟨x, hx, hext⟩ := hτ.2.1
  obtain ⟨S, bd, hS, hlay⟩ :=
    hsup x hx (hnodes x hx) _ d c (at_of_ext hM hτ1 he hext) rfl hd
  obtain ⟨Y, hY⟩ := Arith.setOf hM (yF 0 1 2 3) (fun _ => zero M)
    (push X (push S.al (push S.pr (push S.rr (fun _ => X))))) (fun a => YSet S X a)
    (fun _ => holds_yF hM 0 1 2 3 rfl rfl rfl)
  obtain ⟨a₀, ha₀⟩ := y_nonempty hM hτ hτ1 he rfl hd (rep_chain hM hS.chain hd hlay)
  obtain ⟨a, -, haY, hmin⟩ := hS.wf Y ⟨a₀, yset_inA hM ha₀, (hY a₀).mpr ha₀⟩
  obtain ⟨a', ha', hlt⟩ := y_step hM hS hnodes noMin ((hY a).mp haY)
  exact hmin a' (yset_inA hM ha') ((hY a').mpr ha') hlt

/-- Lemma A' for the full order `P`: the chains for all bounds give the minimum. -/
theorem minimum_all (hS : ∀ bd : Num M, ∃ S : Data M, Supply.Holds S bd) (X : Real M)
    (hX : ∃ x, member x X) : ∃ x, member x X ∧ ∀ y, Ord y x → ¬ member y X :=
  minimum hM X hX fun _ _ _ _ d _ _ _ hd =>
    let ⟨S, hS⟩ := hS (succ d)
    ⟨S, succ d, hS, layDiag_succ hM hd⟩

/-- Lemma A' for the order `P_bd`. -/
theorem minimumL {bd : Num M} {S : Data M} (hS : Supply.Holds S bd) (X : Real M)
    (hX : ∃ x, member x X) : ∃ x, member x X ∧ ∀ y, OrdL bd y x → ¬ member y X := by
  refine Classical.byContradiction fun hcon => ?_
  have noMin : ∀ x, member x X → ∃ y, OrdL bd y x ∧ member y X := fun x hx =>
    Classical.byContradiction fun h => hcon ⟨x, hx, fun y hy hyX => h ⟨y, hy, hyX⟩⟩
  have hnodes : ∀ x, member x X → NodeL bd x := by
    intro x hx
    refine Classical.byContradiction fun hn => ?_
    obtain ⟨x₀, ⟨hx₀, hn₀⟩, hmin⟩ := Arith.least hM
      (.and (.mem (.var 0) 0) (.not (nodeL (.var 1) (.var 0)))) (fun _ => bd) (fun _ => X)
      (fun x => member x X ∧ ¬ NodeL bd x)
      (fun _ => by simp only [Fm.holds, holds_nodeL hM, Arith.Tm.val, Arith.push_zero,
        Arith.push_succ]) ⟨x, hx, hn⟩
    obtain ⟨y, hy, hyX⟩ := noMin x₀ hx₀
    rcases hy with ⟨hny, -, hlt⟩ | ⟨-, h⟩ | ⟨-, h, -⟩
    · exact hmin y hlt ⟨hyX, hny⟩
    · exact hn₀ h
    · exact hn₀ h
  obtain ⟨x, hx, hmin⟩ := minimum hM X hX fun x hx _ e d c he hed _ => by
    obtain ⟨-, e', he', d', c', rfl, hl⟩ := hnodes x hx
    obtain rfl := at_unique hM he he'
    obtain ⟨rfl, rfl⟩ := Z2BM4.DiagramPairing.injective hM hed
    exact ⟨S, bd, hS, hl⟩
  obtain ⟨y, hy, hyX⟩ := noMin x hx
  rcases hy with ⟨-, hn, -⟩ | ⟨hn, -⟩ | ⟨hy', hx', hkb⟩
  · exact hn (hnodes x hx)
  · exact hn (hnodes y hyX)
  · exact hmin y (.inr (.inr ⟨hy'.1, hx'.1, hkb⟩)) hyX

end OneYBounds.Minimum

/-
Adapted from Phyrion, omega-Y-Well-Ordering-Lean, OmegaY/Splice.lean,
OmegaY/Splice/Reservoirs.lean and OmegaY/Splice/IteratedReservoirs.lean,
revision 33c16a8ce8f7e01bb3794881f3ff9109474beaed (Apache-2.0), as copied in
koteitan/wy-wo-por.
Changes: the reflection relation `KeyReflection.R m` below `ω₁` is replaced by the band-0
relation of a finite-band model `W : Bands m 1 X` of Phyrion1343/WO-PTO-Lean, and
`Reflection.finite_reflection` by `Bands.reflect`. A model can weaken a relation only to a
key that fits the parent, so the new atoms and the seam demands carry `TFit` hypotheses.
The definitions of atoms, block indices and classifications are Phyrion's, unchanged.
-/
import OmegaY.Splice.IteratedReservoirs
import WyPto.Band.Sorted

/-!
# The iterated reservoir splice in a finite-band model

`Bands.reflect` with one band reflects every relation among the current labels, and every
relation into the old top whose key is below the control key. This is all that Phyrion's
reservoir splice uses from the reflection below `ω₁`.
-/

namespace WyPto.Band

open OmegaY OmegaY.Splice OmegaY.PTO

variable {X : Type} [LinearOrder X] {m n k : Nat} (W : Bands m 1 X)

/-! ## Atoms that hold in the model -/

/-- An internal atom holds in band 0 of the model. -/
def Holds (e : Atom (Label := X) m n) (f : Fin n → X) : Prop :=
  W.R 0 (Keys.eval e.key f) (f e.parent) (f e.child)

def InternalHolds (G : List (Atom (Label := X) m n)) (f : Fin n → X) : Prop :=
  ∀ e ∈ G, Holds W e f

/-- A top atom holds into the external label `b`. -/
def TopHolds (T : List (TopAtom (Label := X) m n)) (f : Fin n → X) (b : X) : Prop :=
  ∀ e ∈ T, W.R 0 (Keys.eval e.key f) (f e.parent) b

variable {W}

theorem holds_map (mu : Fin n → Fin k) (hmu : StrictMono mu)
    (e : Atom (Label := X) m n) (f : Fin n → X) (h : Fin k → X)
    (hlabels : ∀ i, h (mu i) = f i) (he : Holds W e f) : Holds W (mapAtom mu hmu e) h := by
  change W.R 0 (Keys.eval (Keys.relabel e.key mu) h) (h (mu e.parent)) (h (mu e.child))
  rw [Keys.eval_relabel_of_labels e.key mu f h hlabels, hlabels e.parent, hlabels e.child]
  exact he

theorem top_holds_map (mu : Fin n → Fin k)
    (e : TopAtom (Label := X) m n) (f : Fin n → X) (h : Fin k → X)
    {beta : X} (hlabels : ∀ i, h (mu i) = f i)
    (he : W.R 0 (Keys.eval e.key f) (f e.parent) beta) :
    W.R 0 (Keys.eval (mapTop mu e).key h) (h (mapTop mu e).parent) beta := by
  change W.R 0 (Keys.eval (Keys.relabel e.key mu) h) (h (mu e.parent)) beta
  rw [Keys.eval_relabel_of_labels e.key mu f h hlabels, hlabels e.parent]
  exact he

/-- A moved reserve atom gives a new atom with a weaker key, if the new key fits. -/
theorem holds_weakened_copy (mu : Fin n → Fin k)
    (e : Atom (Label := X) m n) (fresh : Atom (Label := X) m k)
    (f : Fin n → X) (h : Fin k → X) (hh : StrictMono h)
    (hlabels : ∀ i, h (mu i) = f i)
    (hp : fresh.parent = mu e.parent) (hc : fresh.child = mu e.child)
    (hfit : TFit fresh.key fresh.parent)
    (hkey : Keys.eval fresh.key h ≤ Keys.eval (Keys.relabel e.key mu) h)
    (he : Holds W e f) : Holds W fresh h := by
  have hF := fits_of_tfit hfit hh
  unfold Holds
  rw [hp, hc, hlabels e.parent, hlabels e.child]
  rw [hp, hlabels e.parent] at hF
  apply W.weaken _ hF
  · simpa only [Keys.eval_relabel_of_labels e.key mu f h hlabels] using hkey
  · exact he

theorem demand_top_holds
    {T N : List (TopAtom (Label := X) m n)} (hCovered : DemandCovered T N)
    {f : Fin n → X} {beta : X} (hMono : StrictMono f)
    (hFit : ∀ d ∈ N, TFit d.key d.parent)
    (hT : TopHolds W T f beta) : TopHolds W N f beta := by
  intro d hd
  obtain ⟨t, ht, hp, hk⟩ := hCovered d hd
  have hF := fits_of_tfit (hFit d hd) hMono
  rw [hp] at hF ⊢
  exact W.weaken (hT t ht) hF (Keys.eval_le_of_template_le _ _ _ hMono hk)

theorem holds_weakened_seam (cut : Fin n)
    (d : TopAtom (Label := X) m n) (e : Atom (Label := X) m (width cut))
    (f g : Fin n → X) (hmono : StrictMono (labels cut f g))
    (hp : e.parent = old cut d.parent) (hc : e.child = boundary cut)
    (hfit : TFit e.key e.parent)
    (hk : Keys.eval e.key (labels cut f g) ≤
      Keys.eval (Keys.relabel d.key (old cut)) (labels cut f g))
    (hd : W.R 0 (Keys.eval d.key g) (g d.parent) (f cut)) :
    Holds W e (labels cut f g) := by
  have hF := fits_of_tfit hfit hmono
  unfold Holds
  rw [hp, hc, labels_old, labels_boundary]
  rw [hp, labels_old] at hF
  apply W.weaken _ hF
  · simpa only [Keys.eval_relabel_of_labels d.key (old cut) g (labels cut f g)
      (labels_old cut f g)] using hk
  · exact hd

/-! ## One reflection step with the whole reserve -/

/-- All data that survives between two successive reflection steps, in the model. -/
structure ReservoirState
    (G F : List (Atom (Label := X) m n))
    (T : List (TopAtom (Label := X) m n))
    (control : TopAtom (Label := X) m n)
    (f : Fin n → X) (beta : X) : Prop where
  strict : StrictMono f
  bounded : Reflection.Bounded f beta
  graph : InternalHolds W G f
  internal : InternalHolds W F f
  virtual : TopHolds W T f beta
  controlled : W.R 0 (Keys.eval control.key f) (f control.parent) beta

/-- `Bands.reflect` with band 0 gives Phyrion's finite reflection: the reflected labels keep
the listed internal atoms, and bring every demand below the control into the cut. -/
theorem band_reflection (G : List (Atom (Label := X) m n))
    (N : List (TopAtom (Label := X) m n)) (f : Fin n → X) (cut : Fin n)
    {theta : Keys.Key m X} {top : X} (hmono : StrictMono f)
    (hbound : Reflection.Bounded f top)
    (hG : InternalHolds W G f)
    (hkeys : ∀ e ∈ N, Keys.eval e.key f < theta)
    (hN : TopHolds W N f top) (hcontrol : W.R 0 theta (f cut) top) :
    ∃ g : Fin n → X, StrictMono g ∧ Reflection.Bounded g (f cut) ∧
      (∀ i, i < cut → g i = f i) ∧ (∀ i, g i ≤ f i) ∧
      InternalHolds W G g ∧ TopHolds W N g (f cut) := by
  obtain ⟨g, gs, gb, fix, inn, ends⟩ := W.reflect f cut hmono hbound hcontrol
  refine ⟨g, gs, gb, fix, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i < cut
    · exact le_of_eq (fix i hi)
    · exact le_trans (le_of_lt (gb i)) (hmono.monotone (le_of_not_gt hi))
  · intro e he
    exact inn 0 e.key e.parent e.child (hG e he)
  · intro e he
    exact ends 0 e.key e.parent (Or.inr ⟨rfl, hkeys e he⟩) (hN e he)

/-- The same external `beta` controls the next step (Phyrion's `splice_reservoirs`). -/
theorem splice_reservoirs
    (G F : List (Atom (Label := X) m n))
    (T N : List (TopAtom (Label := X) m n))
    (control : TopAtom (Label := X) m n)
    (H : List (Atom (Label := X) m (width control.parent)))
    (f : Fin n → X) (beta : X)
    (hState : ReservoirState (W := W) G F T control f beta)
    (hCovered : DemandCovered T N)
    (hKeys : ∀ d ∈ N, Keys.templateKey d.key < Keys.templateKey control.key)
    (hFitN : ∀ d ∈ N, TFit d.key d.parent)
    (hFitH : ∀ e ∈ H, TFit e.key e.parent)
    (hClass : ∀ e ∈ H, ReservoirClassified control.parent G F N e) :
    ∃ g : Fin n → X,
      (∀ i, i < control.parent → g i = f i) ∧
      (∀ i, g i ≤ f i) ∧
      (∀ i, labels control.parent f g (moved control.parent i) = f i) ∧
      ReservoirState (W := W) H
        (F.map (mapAtom (moved control.parent) (moved_strictMono control.parent)))
        (T.map (mapTop (moved control.parent)))
        (mapTop (moved control.parent) control)
        (labels control.parent f g) beta := by
  have hInternal : InternalHolds W (G ++ F) f := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hState.graph e he
    · exact hState.internal e he
  have hDemands := demand_top_holds hCovered hState.strict hFitN hState.virtual
  have hBelow : ∀ d ∈ N, Keys.eval d.key f < Keys.eval control.key f := by
    intro d hd
    exact Keys.eval_lt_of_template_lt _ _ _ hState.strict (hKeys d hd)
  obtain ⟨g, hgm, hgb, hFix, hLe, hOld, hSeam⟩ :=
    band_reflection (G ++ F) N f control.parent hState.strict hState.bounded hInternal hBelow
      hDemands hState.controlled
  have hMove := labels_moved control.parent f g hFix
  have hMono := labels_strictMono control.parent f g hState.strict hgm hgb
  refine ⟨g, hFix, hLe, hMove, ?_⟩
  refine ⟨hMono, labels_bounded control.parent f g hState.bounded hgb, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases hClass e he with ⟨s, hs, rfl⟩ | ⟨s, hs, hp, hc, hk⟩ | ⟨d, hd, hp, hc, hk⟩
    · exact holds_map (old control.parent) (old_strictMono control.parent) s g
        (labels control.parent f g) (labels_old control.parent f g)
        (hOld s (List.mem_append_left F hs))
    · exact holds_weakened_copy (moved control.parent) s e f (labels control.parent f g)
        hMono hMove hp hc (hFitH e he) (Keys.eval_le_of_template_le _ _ _ hMono hk)
        (hState.internal s hs)
    · exact holds_weakened_seam control.parent d e f g hMono hp hc (hFitH e he)
        (Keys.eval_le_of_template_le _ _ _ hMono hk) (hSeam d hd)
  · intro e he
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
    exact holds_map (moved control.parent) (moved_strictMono control.parent) s f
      (labels control.parent f g) hMove (hState.internal s hs)
  · intro e he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    exact top_holds_map (moved control.parent) t f (labels control.parent f g)
      hMove (hState.virtual t ht)
  · exact top_holds_map (moved control.parent) control f (labels control.parent f g)
      hMove hState.controlled

/-! ## Iteration over the blocks -/

theorem ReservoirState.cast
    {G F : List (Atom (Label := X) m n)}
    {T : List (TopAtom (Label := X) m n)}
    {control : TopAtom (Label := X) m n} {f : Fin n → X} {beta : X}
    (hState : ReservoirState (W := W) G F T control f beta) (h : n = k) :
    ReservoirState (W := W)
      (G.map (mapAtom (Fin.cast h) (fin_cast_strictMono h)))
      (F.map (mapAtom (Fin.cast h) (fin_cast_strictMono h)))
      (T.map (mapTop (Fin.cast h))) (mapTop (Fin.cast h) control)
      (fun i => f (Fin.cast h.symm i)) beta := by
  subst k
  have hAtom : mapAtom id strictMono_id =
      (id : Atom (Label := X) m n → Atom (Label := X) m n) := by
    funext e
    exact mapAtom_id e
  have hTop : mapTop id =
      (id : TopAtom (Label := X) m n → TopAtom (Label := X) m n) := by
    funext e
    exact mapTop_id e
  change ReservoirState (W := W) (G.map (mapAtom id strictMono_id))
    (F.map (mapAtom id strictMono_id)) (T.map (mapTop id)) (mapTop id control) f beta
  rw [hAtom, hTop]
  simpa only [List.map_id, id_eq] using hState

/-- A cut-indexed version of the single reflection step. -/
theorem splice_reservoirs_at_cut
    (cut : Fin n) (G F : List (Atom (Label := X) m n))
    (T N : List (TopAtom (Label := X) m n))
    (control : TopAtom (Label := X) m n)
    (H : List (Atom (Label := X) m (width cut)))
    (f : Fin n → X) (beta : X)
    (hCut : control.parent = cut)
    (hState : ReservoirState (W := W) G F T control f beta)
    (hCovered : DemandCovered T N)
    (hKeys : ∀ d ∈ N, Keys.templateKey d.key < Keys.templateKey control.key)
    (hFitN : ∀ d ∈ N, TFit d.key d.parent)
    (hFitH : ∀ e ∈ H, TFit e.key e.parent)
    (hClass : ∀ e ∈ H, ReservoirClassified cut G F N e) :
    ∃ h : Fin (width cut) → X,
      (∀ i, h (moved cut i) = f i) ∧
      ReservoirState (W := W) H (F.map (mapAtom (moved cut) (moved_strictMono cut)))
        (T.map (mapTop (moved cut))) (mapTop (moved cut) control) h beta := by
  subst cut
  obtain ⟨g, _hFix, _hLe, hMove, hNext⟩ :=
    splice_reservoirs G F T N control H f beta hState hCovered hKeys hFitN hFitH hClass
  exact ⟨_, hMove, hNext⟩

theorem block_reservoir_step {x y : Nat} (hRoot : y < x) (b : Nat)
    (G : List (Atom (Label := X) m (blockWidth x y b)))
    (H : List (Atom (Label := X) m (blockWidth x y (b + 1))))
    (F : List (Atom (Label := X) m x))
    (T : List (TopAtom (Label := X) m x)) (control : TopAtom (Label := X) m x)
    (N : List (TopAtom (Label := X) m (blockWidth x y b)))
    (f : Fin (blockWidth x y b) → X) (beta : X)
    (hRootControl : control.parent = ⟨y, hRoot⟩)
    (hState : ReservoirState (W := W) G
      (F.map (mapAtom (blockSource hRoot b) (blockSource_strictMono hRoot b)))
      (T.map (mapTop (blockSource hRoot b))) (mapTop (blockSource hRoot b) control) f beta)
    (hCovered : DemandCovered (T.map (mapTop (blockSource hRoot b))) N)
    (hKeys : ∀ d ∈ N, Keys.templateKey d.key <
      Keys.templateKey (mapTop (blockSource hRoot b) control).key)
    (hFitN : ∀ d ∈ N, TFit d.key d.parent)
    (hFitH : ∀ e ∈ H, TFit e.key e.parent)
    (hClass : BlockReservoirGeometry hRoot b G
      (F.map (mapAtom (blockSource hRoot b) (blockSource_strictMono hRoot b))) N H) :
    ∃ h : Fin (blockWidth x y (b + 1)) → X,
      (∀ i, h (blockMoved hRoot b i) = f i) ∧
      ReservoirState (W := W) H
        (F.map (mapAtom (blockSource hRoot (b + 1)) (blockSource_strictMono hRoot (b + 1))))
        (T.map (mapTop (blockSource hRoot (b + 1))))
        (mapTop (blockSource hRoot (b + 1)) control) h beta := by
  have hCut : (mapTop (blockSource hRoot b) control).parent = blockCut hRoot b := by
    change blockSource hRoot b control.parent = _
    rw [hRootControl, blockSource_root]
  have hFitH' : ∀ e ∈ H.map (mapAtom (Fin.cast (width_blockCut hRoot b).symm)
      (fin_cast_strictMono _)), TFit e.key e.parent := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact tfit_relabel (hFitH e' he') (fin_cast_strictMono _)
  obtain ⟨g, hMove, hNext⟩ := splice_reservoirs_at_cut (blockCut hRoot b) _ _ _ N _ _ f beta
    hCut hState hCovered hKeys hFitN hFitH' hClass
  let h : Fin (blockWidth x y (b + 1)) → X :=
    fun i => g (Fin.cast (width_blockCut hRoot b).symm i)
  refine ⟨h, ?_, ?_⟩
  · intro i
    have hCast : Fin.cast (width_blockCut hRoot b).symm
        (Fin.cast (width_blockCut hRoot b) (moved (blockCut hRoot b) i)) =
        moved (blockCut hRoot b) i := Fin.ext rfl
    simpa only [h, blockMoved, hCast] using hMove i
  · have hCast := hNext.cast (width_blockCut hRoot b)
    simpa only [atoms_cast_roundtrip, block_cast_internal, block_cast_virtual,
      block_cast_control, block_internal_reserve_succ, block_virtual_reserve_succ,
      block_control_succ] using hCast

/-- Every finite number of splices has labels below the original external bound
(Phyrion's `iterated_reservoirs`, in the model). -/
theorem iterated_reservoirs {x y : Nat} (hRoot : y < x)
    (G : (b : Nat) → List (Atom (Label := X) m (blockWidth x y b)))
    (F : List (Atom (Label := X) m x))
    (T : List (TopAtom (Label := X) m x)) (control : TopAtom (Label := X) m x)
    (N : (b : Nat) → List (TopAtom (Label := X) m (blockWidth x y b)))
    (f₀ : Fin (blockWidth x y 0) → X) (beta : X)
    (hRootControl : control.parent = ⟨y, hRoot⟩)
    (hInitial : ReservoirState (W := W) (G 0)
      (F.map (mapAtom (blockSource hRoot 0) (blockSource_strictMono hRoot 0)))
      (T.map (mapTop (blockSource hRoot 0))) (mapTop (blockSource hRoot 0) control) f₀ beta)
    (hCovered : ∀ b, DemandCovered (T.map (mapTop (blockSource hRoot b))) (N b))
    (hKeys : ∀ b d, d ∈ N b → Keys.templateKey d.key <
      Keys.templateKey (mapTop (blockSource hRoot b) control).key)
    (hFitN : ∀ b d, d ∈ N b → TFit d.key d.parent)
    (hFitG : ∀ b e, e ∈ G (b + 1) → TFit e.key e.parent)
    (hClass : ∀ b, BlockReservoirGeometry hRoot b (G b)
      (F.map (mapAtom (blockSource hRoot b) (blockSource_strictMono hRoot b))) (N b) (G (b + 1))) :
    ∀ b, ∃ f : Fin (blockWidth x y b) → X,
      ReservoirState (W := W) (G b)
        (F.map (mapAtom (blockSource hRoot b) (blockSource_strictMono hRoot b)))
        (T.map (mapTop (blockSource hRoot b))) (mapTop (blockSource hRoot b) control) f beta ∧
      (∀ i, f (blockSource hRoot b i) = f₀ (blockSource hRoot 0 i)) := by
  intro b
  induction b with
  | zero => exact ⟨f₀, hInitial, fun _ => rfl⟩
  | succ b ih =>
    obtain ⟨f, hf, hSource⟩ := ih
    obtain ⟨h, hReuse, hh⟩ := block_reservoir_step hRoot b (G b) (G (b + 1)) F T control
      (N b) f beta hRootControl hf (hCovered b) (hKeys b) (hFitN b) (hFitG b) (hClass b)
    refine ⟨h, hh, ?_⟩
    intro i
    rw [← blockMoved_source hRoot b i, hReuse, hSource]

end WyPto.Band

#print axioms WyPto.Band.band_reflection
#print axioms WyPto.Band.iterated_reservoirs

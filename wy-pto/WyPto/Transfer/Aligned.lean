import WyPto.Transfer.MotionTop

/-!
# Regions that have not been shifted by an ancestor
-/

namespace WyPto.Cmp
open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Expansion (Preparation)

variable {f : List Nat} {l d e j k : Nat} {p : Preparation f l} {ctx : Context}
  {c : Column} {C K S T : Row} {it a : Item} {r : Ref} {x : Cell}

theorem Movement.below (a : Movement p ctx C K e) (h : MarkerContext p ctx)
    (hs : Inside C e S) : S < official p.lastTop.row := by
  obtain ⟨m,x,hm,hx,hr⟩ := a.marker
  obtain ⟨_,_,_,_,_,_,_,hlt⟩ := WyPto.Mountain.marker_root_row p h.last hm hx
  rw [hr] at hlt
  have he := (Inside.iff_stored.mp hs).2.trans_le (a.gap _ List.mem_cons_self hlt)
  simpa only [JumpLaw.official_stored] using official_strictMono (JumpLaw.one_le_stored _) he

theorem Movement.window (a : Movement p ctx C K e) (h1 : C < S) (h2 : S ≤ K) :
    Inside C e S :=
  ⟨h1, Row.jump_le_of_lt_bump h1.le (h2.trans_lt (Row.lt_cap_of_jump_le a.jump))⟩

theorem Movement.image_eq (a : Movement p ctx C K e) (hs : Inside C e S)
    (hi : Image p ctx S T) : T = Row.lift C K S := by
  cases hi with
  | fixed hf => exact False.elim (hf _ _ _ a hs)
  | lift b ht =>
    obtain ⟨rfl,rfl,rfl⟩ := a.unique b hs ht
    rfl

theorem Movement.origin (a : Movement p ctx C K e) (ht : Inside C e T) (hk : K < T)
    (ho : Origin p ctx T k) : ∃ S, Source ctx S k ∧ C < S ∧ T = Row.lift C K S := by
  rcases ho with ⟨D,L,i,b,h1,h2⟩ | ⟨S,hs,hi⟩
  · obtain ⟨rfl,rfl,rfl⟩ := a.unique b ht (b.window h1 h2)
    exact absurd hk (not_lt.mpr h2)
  cases hi with
  | fixed hf => exact False.elim (hf _ _ _ a ht)
  | lift b hi =>
    obtain ⟨rfl,rfl,rfl⟩ := a.unique b ht (b.image hi).1
    exact ⟨_,hs,hi.1,rfl⟩

theorem origin_fixed (hf : Fixed p ctx T) (ho : Origin p ctx T k) : Source ctx T k := by
  rcases ho with ⟨_,_,_,a,h1,h2⟩ | ⟨S,hs,hi⟩
  · exact False.elim (hf _ _ _ a (a.window h1 h2))
  cases hi with
  | fixed => exact hs
  | lift a h => exact False.elim (hf _ _ _ a (a.image h).1)

structure Aligned (p : Preparation f l) (ctx : Context) (d : Nat) (it : Item) : Prop where
  same : ∀ R, inRegion d it.target R = true ↔ inRegion d it.source R = true
  inside : ∀ R, inRegion d it.source R = true → ∀ C K e, Movement p ctx C K e →
    Inside C e R → inRegion d it.source C = true

theorem Aligned.base {z : Nat × Item} (h : MarkerContext p ctx)
    (hp : z ∈ lowerItems (official p.lastTop.row)) : Aligned p ctx z.1 z.2 := by
  obtain ⟨k,j,_,hj,rfl⟩ := RowLaw.mem_lowerItems hp
  refine ⟨fun _ => Iff.rfl,?_⟩
  intro R hr C K e a hi
  have he : e ≤ k := by
    by_contra! hgt
    have hlt := a.below h hi
    have ht : Row.jump R (official p.lastTop.row) ≤ k+1 :=
      same_band (RowLaw.inRegion_slot_iff.mp hr).1 (RowLaw.self_inRegion _ _)
    have ht' : Inside C e (official p.lastTop.row) := by
      refine ⟨hi.1.trans hlt,Row.jump_le_iff.mpr ?_⟩
      intro i hle
      rw [Row.jump_le_iff.mp hi.2 _ hle,Row.jump_le_iff.mp ht i (by omega)]
    exact lt_irrefl _ (a.below h ht')
  rw [RowLaw.inRegion_iff']
  intro i hge
  exact (Row.jump_le_iff.mp hi.2 _ (he.trans hge)).trans (RowLaw.inRegion_iff'.mp hr i hge)

theorem Aligned.child (g : Aligned p ctx (d+2) it) (h : MarkerContext p ctx)
    (hit : Reach ctx (official p.lastTop.row) (d+2) it)
    (hs : a.source = slot (d+2) it.source j)
    (ht : a.target = slot (d+2) it.target j)
    (hle : ∀ r x, topIn ctx.source ctx.rootColumn (d+2) it.source = some (r,x) →
      mkAscends ctx (some (r,x)) = .ok true → j ≤ (official x.row).coeff d) :
    Aligned p ctx (d+1) a := by
  constructor
  · intro R
    rw [hs,ht,RowLaw.inRegion_slot_iff,RowLaw.inRegion_slot_iff,g.same]
  intro R hr C K e b hi
  rw [hs,RowLaw.inRegion_slot_iff] at hr ⊢
  have hC := g.inside R hr.1 C K e b hi
  refine ⟨hC,le_antisymm ((RowLaw.coeff_le_of_inRegion hC hr.1 hi.1.le).trans_eq hr.2) ?_⟩
  rcases le_or_gt e d with he | he
  · exact (hr.2.symm.trans (Row.jump_le_iff.mp hi.2 d he).symm).le
  obtain ⟨r,x,hx,heq⟩ := b.is_top h hC he
  simpa only [heq] using hle r x hx (b.ascends h hit hx heq)

theorem Aligned.one (g : Aligned p ctx 1 it) :
    it.source = it.target ∧ Fixed p ctx it.source := by
  refine ⟨RowLaw.inRegion_one_iff.mp ((g.same _).mpr (RowLaw.self_inRegion _ _)),?_⟩
  intro C K e b hi
  have he := g.inside _ (RowLaw.self_inRegion _ _) _ _ _ b hi
  exact hi.1.ne (RowLaw.inRegion_one_iff.mp he)

theorem Aligned.no_ascent (g : Aligned p ctx (d+2) it) (h : MarkerContext p ctx)
    (hit : Reach ctx (official p.lastTop.row) (d+2) it)
    (hv : mkAscends ctx (topIn ctx.source ctx.rootColumn (d+2) it.source) = .ok false)
    (ht : inRegion (d+2) it.target T = true) (ho : Origin p ctx T k) :
    ∃ S m x, nodeAt ctx.source ctx.x S = some (m,x) ∧
      inRegion (d+2) it.source S = true ∧ S.coeff d = T.coeff d := by
  have haux : ∀ C K e, Movement p ctx C K e → Inside C e T →
      inRegion (d+2) it.source C = true ∧ e ≤ d := by
    intro C K e a hi
    have hC := g.inside T ((g.same T).mp ht) C K e a hi
    refine ⟨hC,?_⟩
    by_contra! hgt
    obtain ⟨r,x,hx,heq⟩ := a.is_top h hC hgt
    rw [hx,a.ascends h hit hx heq] at hv; cases hv
  rcases ho with ⟨C,K,e,a,h1,h2⟩ | ⟨S,⟨m,x,hm,_⟩,hi⟩
  · have hi := a.window h1 h2
    obtain ⟨hC,he⟩ := haux _ _ _ a hi
    obtain ⟨n,y,hn,hny,heq⟩ := a.marker
    have hrow : WyPto.Mountain.RowIn p.reduced ctx.x (stored C) := by
      obtain ⟨b,hb,hby⟩ := hny
      exact ⟨b,(p.marker_iff.mp hn).1 ▸ hb,_,_,hby,by assumption⟩
    have hl : stored C < p.lastTop.row := by
      simpa only [Classification.stored_official (p.top_row_gt_one h.last).le] using
        stored_strictMono (reach_lt hit _ hC)
    obtain ⟨⟨q,z⟩,hz,hz'⟩ := real_of_rowIn p.initial_valid (Total.stored_pos _)
      ((low_rows h.last h.upper hl).mp hrow)
    have hnode := JumpLaw.nodeAt_eq_of_mem p.initial_build hz
    rw [hz',JumpLaw.official_stored,← h.source] at hnode
    exact ⟨_,_,_,hnode,hC,Row.jump_le_iff.mp hi.2 _ he⟩
  cases hi with
  | fixed => exact ⟨_,_,_,hm,(g.same _).mp ht,rfl⟩
  | @lift C K e a hi =>
    obtain ⟨hC,he⟩ := haux _ _ _ a (a.image hi).1
    exact ⟨_,_,_,hm,band_of_jump hC (by have := hi.2; omega),
      (Row.jump_le_iff.mp hi.2 _ he).symm.trans (Row.jump_le_iff.mp (a.image hi).1.2 _ he)⟩

end WyPto.Cmp

#print axioms WyPto.Cmp.Aligned.no_ascent

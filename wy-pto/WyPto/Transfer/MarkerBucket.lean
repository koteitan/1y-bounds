import WyPto.Transfer.ReachedMarker

/-!
# Using the precomputed weak markers in the item program

The ascent decision is now a membership test. The other two queries
read the reduced mountain, where the weak expansion runs. An inherited
clean row remembers the reachable item at which the test succeeded.
-/

namespace WyPto.Cmp

open OmegaY OmegaY.Canonical OmegaY.Official OmegaY.Official.Recon
open OmegaY.Expansion (Preparation BucketMem weakParent)

/-- The data needed to use the weak marker table in one output column. -/
structure MarkerContext {f : List Nat} {l : Nat} (p : Preparation f l) (ctx : Context) : Prop where
  last : 1 < l
  source : ctx.source = p.initial
  run : RunCtx (f ++ [l]) ctx p.lastTop p.root

variable {f : List Nat} {l : Nat} {p : Preparation f l}
    {ctx : Context} {m r : Ref} {x rc : Cell} {d : Nat} {it : Item}

def bucketAsc (marked : Array (List Ref)) (ctx : Context) : Option (Ref × Cell) → Result Bool
  | none => .ok false
  | some (_,rc) =>
    match nodeAt ctx.source ctx.x (official rc.row) with
    | none => .ok false
    | some (m,_) => .ok (decide (m ∈ marked[ctx.x]?.getD []))

def tableOracles (marked : Array (List Ref)) (reduced : Mountain) (cr : Nat) : Oracles where
  asc := bucketAsc marked
  cleanLeft := fun ctx it m cs =>
    if it.cutBottom then mkCleanLeft {ctx with source := reduced} m else leftColumn cs
  gens := fun ctx _ m _ => mkGenerations reduced cr (ctx.x+1) m 0

def bucketOracles (p : Preparation f l) : Oracles :=
  tableOracles p.marked p.reduced p.root.column

theorem MarkerContext.upper (h : MarkerContext p ctx) : ctx.x ≤ f.length := by
  have hx := h.run.xle
  simpa [h.run.last, h.source, build_size p.initial_build] using hx

private theorem MarkerContext.node (h : MarkerContext p ctx)
    (ha : mkAscends ctx (some (r,rc)) = .ok true) :
    ∃ m x, nodeAt ctx.source ctx.x (official rc.row) = some (m,x) := by
  obtain ⟨ρ, he, ⟨m,x⟩, hmem, hrow⟩ := RowLaw.node_of_ascends h.run (mkAscends_imp ha)
  cases Option.some.inj he
  have hn := JumpLaw.nodeAt_eq_of_mem h.run.top.build hmem
  rw [hrow] at hn
  exact ⟨m, x, hn⟩

theorem MarkerContext.asc (h : MarkerContext p ctx)
    (hit : Reach ctx (official p.lastTop.row) (d+2) it) :
    let rho := topIn ctx.source ctx.rootColumn (d+2) it.source
    mkAscends ctx rho = bucketAsc p.marked ctx rho := by
  dsimp only
  cases ht : topIn ctx.source ctx.rootColumn (d+2) it.source with
  | none => rfl
  | some pair =>
    obtain ⟨r, rc⟩ := pair
    obtain ⟨_, b, _, hb, _⟩ := mkAscends_run h.run.top.build (some (r,rc))
    rw [hb, bucketAsc]
    cases hn : nodeAt ctx.source ctx.x (official rc.row) with
    | none =>
      cases b with
      | false => rfl
      | true =>
        obtain ⟨_, _, he⟩ := h.node hb
        rw [hn] at he
        cases he
    | some source =>
      obtain ⟨m, x⟩ := source
      have he := reached_marker_iff h.last h.source h.run.rootc h.run.xgt h.upper hit ht hn
      rw [hb, Except.ok.injEq, BucketMem] at he
      congr 1
      exact Bool.eq_iff_iff.mpr (he.trans (decide_eq_true_iff.symm))

/-- A clean row originates at an ascending item or is inherited unchanged. -/
private theorem clean_child {cs : List Item} {c : Item} {C : Row}
    (h : childItemsO mkOracles ctx (d+2) it = .ok cs)
    (hc : c ∈ cs) (he : c.clean = some C) :
    it.clean = some C ∨ ∃ r rc,
      topIn ctx.source ctx.rootColumn (d+2) it.source = some (r,rc) ∧
      C = official rc.row ∧ mkAscends ctx (some (r,rc)) = .ok true := by
  unfold childItemsO at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h; cases hc
  · cases ha : mkAscends ctx (topIn ctx.source ctx.rootColumn (d+2) it.source) with
    | error e => simp [show mkOracles.asc = mkAscends from rfl, ha] at h
    | ok b =>
      simp only [show mkOracles.asc = mkAscends from rfl, ha] at h
      cases b with
      | false =>
        rw [if_pos (by decide)] at h
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · cases h
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
          cases he
      | true =>
        cases ht : topIn ctx.source ctx.rootColumn (d+2) it.source with
        | none => rw [ht, mkAscends_none] at ha; cases ha
        | some pair =>
          obtain ⟨r, rc⟩ := pair
          rw [ht] at ha h
          cases hi : it.clean with
          | none =>
            right
            refine ⟨r, rc, rfl, ?_, ha⟩
            simp only [hi, not_true_eq_false, if_false] at h
            split at h <;> cases h <;>
              obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc <;>
              split_ifs at he <;> cases he <;> rfl
          | some D =>
            left
            simp only [hi, not_true_eq_false, if_false] at h
            split at h
            · simp [throw, throwThe, MonadExceptOf.throw] at h
            · split at h
              · cases h
              · split at h
                · simp [throw, throwThe, MonadExceptOf.throw] at h
                · cases h
                  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
                  split_ifs at he <;> cases he <;> rfl

/-- Every clean source can be read and is a stable weak marker. -/
theorem MarkerContext.clean (h : MarkerContext p ctx) {C : Row}
    (hit : Reach ctx (official p.lastTop.row) d it) (he : it.clean = some C) :
    ∃ m x, nodeAt ctx.source ctx.x C = some (m,x) ∧
      StableEdge p m ∧ BucketMem p.marked ctx.x m := by
  induction hit with
  | base hp =>
    obtain ⟨_, _, _, _, hp⟩ := RowLaw.mem_lowerItems hp
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    cases he
  | child hit hcs hc ih =>
    rcases clean_child hcs hc he with hi | ⟨r, rc, ht, rfl, ha⟩
    · exact ih hi
    obtain ⟨m, x, hn⟩ := h.node ha
    exact ⟨m, x, hn, (reached_stable h.last h.source h.run.rootc h.upper hit ht hn).1,
      (reached_marker_iff h.last h.source h.run.rootc h.run.xgt h.upper hit ht hn).mp ha⟩

private theorem reduced_gen {g : Nat} (hg : WyPto.Mountain.MarkerGen p m g)
    {fuel : Nat} (hf : m.column < fuel) (acc : Nat) :
    mkGenerations p.reduced p.root.column fuel m acc = .ok (acc + g) := by
  induction hg generalizing fuel acc with
  | root m hm =>
    cases fuel with
    | zero => omega
    | succ n => simp [mkGenerations, hm, pure, Except.pure]
  | step m q g hright _ hw _ ih =>
    have hlt := (Expansion.weakParent_iff_twoLeg.mp hw).column_lt
    cases fuel with
    | zero => omega
    | succ n =>
      have he := ih (fuel := n) (by omega) (acc+1)
      simp only [mkGenerations, if_neg (not_le.mpr hright), liftE, hw, Except.mapError,
        bind, Except.bind, he]
      rw [show acc+1+g = acc+(g+1) by omega]

theorem MarkerContext.clean_queries (h : MarkerContext p ctx) {C : Row}
    (hit : Reach ctx (official p.lastTop.row) d it) (he : it.clean = some C)
    (hn : nodeAt ctx.source ctx.x C = some (m,x)) :
    mkOracles.cleanLeft ctx it m x = (bucketOracles p).cleanLeft ctx it m x ∧
    mkOracles.gens ctx C m x = (bucketOracles p).gens ctx C m x := by
  obtain ⟨m',x',hn',hs,hm⟩ := h.clean hit he
  cases Option.some.inj (hn.symm.trans hn')
  have hx : m.column = ctx.x := (RowLaw.realNodes_column (RowLaw.nodeAt_spec hn).1).1
  obtain ⟨g,hg⟩ := WyPto.Mountain.markerGen_of_bucket p hm
  have hf : m.column < ctx.x+1 := by omega
  constructor
  · cases hg with
    | root _ he =>
      have := h.run.rootc
      have := h.run.xgt
      omega
    | step _ q _ _ _ hw _ =>
      simp only [mkOracles, bucketOracles, tableOracles, mkCleanLeft, h.source, (hs.step h.last q).mpr hw, hw]
  · simp only [mkOracles, bucketOracles, tableOracles, h.source, h.run.rootc,
      (markerGen_run hg h.last hs hf 0).2, reduced_gen hg hf 0]

end WyPto.Cmp

#print axioms WyPto.Cmp.MarkerContext.clean
#print axioms WyPto.Cmp.MarkerContext.clean_queries

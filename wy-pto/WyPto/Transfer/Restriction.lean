import WyPto.Transfer.Interval

/-! Restricting a block to a shorter source or target prefix. -/
namespace WyPto.Chain.Subdivision
open OmegaY OmegaY.Canonical OmegaY.Expansion OmegaY.Geometry
noncomputable section
variable {A B C D : Mountain} {p i j : Nat} {a : Column} {x y : Cell} {r s : Ref} {v : List Nat}
open WyPto.Cmp WyPto.Mountain
variable {f : List Nat} {l n m : Nat} {t : Preparation f l} {hl : 1 < l}

variable {q k L w root : Nat}

def Same (A B : Mountain) (L : Nat) := ∀ p, p < L → A[p]? = B[p]?

theorem Same.at_col (h : Same A B L) (hp : p < L) : col A p = col B p := by
  simp only [col,h _ hp]

theorem Same.lt (h : Same A B L) (hp : p < L) (ha : p < A.size) : p < B.size :=
  (Array.getElem?_eq_some_iff.mp ((h p hp).symm.trans (col_read ha))).1

theorem Same.symm (h : Same A B L) : Same B A L := fun p hp => (h p hp).symm

theorem Same.small (h : Same A B L) (hl : k ≤ L) : Same A B k :=
  fun p hp => h p (hp.trans_le hl)

theorem Same.trans (h : Same A B L) (g : Same B C L) : Same A C L :=
  fun p hp => (h p hp).trans (g p hp)

theorem Same.path (h : Same A B L) (hv : MountainValid A)
    (e : RawRefPath A r s) (hr : r.column < L) : RawRefPath B r s := by
  induction e with
  | refl => exact .refl _
  | @cons x z a step _ ih =>
    obtain ⟨u,v,w,hu,hv',he,hw⟩ := step
    have lt := ((col_valid hv (read_column (read_of_cell hu))).stored_valid _ _
      _ (read_of_cell (r:=⟨x.column,x.index+1⟩) hv') he).1
    have hz : z.column < L := lt.trans hr
    refine .cons ⟨u,v,w,?_,?_,he,?_⟩ (ih hz)
    · exact (cellAt_eq_of_column_eq (h x.column hr)).symm.trans hu
    · exact (cellAt_eq_of_column_eq (ref:=⟨x.column,x.index+1⟩) (h x.column hr)).symm.trans hv'
    · exact (cellAt_eq_of_column_eq (h z.column hz)).symm.trans hw

theorem Same.related (h : Same A B L) (hv : MountainValid A)
    (hp : p < L) (hq : q < L) (e : Related A p i q j) : Related B p i q j := by
  rcases e with a|b|⟨l,k,t⟩
  · exact .inl a
  · exact .inr (.inl b)
  refine .inr (.inr ⟨l,k,?_⟩)
  rcases t with t|⟨x,y,s,hx,hy,hl,hr⟩
  · exact .inl (h.path hv t hq)
  exact .inr ⟨x,y,s,by rw [read,← h.at_col hp]; exact hx,by rw [read,← h.at_col hq]; exact hy,hl,hr⟩

namespace Map
variable {F : Map}

theorem Shape.change (h : F.Shape A B p) (hs : col A p = col C p)
    (ht : col B (F.dest p) = col D (F.dest p)) : F.Shape C D p := by
  constructor
  · exact h.zero
  · rw [← hs,← ht,h.end_eq]
  · rw [← hs]; exact h.strict
  · simp only [row,← hs,← ht]; exact h.deg

theorem send_change (F : Map) (e : Edge)
    (h : col B (F.dest e.1.column) = col D (F.dest e.1.column)) :
    F.send B e = F.send D e := by
  have hh : steps B (F.dest e.1.column) = steps D (F.dest e.1.column) := by
    funext i; simp only [steps,row,h]
  simp only [send,hh]

theorem Copy.change (h : F.Copy A B p) (hv : MountainValid A)
    (hp : 0 < p) (hs : p < A.size) (he : col A p = col C p)
    (ht : ∀ x, x ≤ p → col B (F.dest x) = col D (F.dest x)) : F.Copy C D p := by
  have hh (xs : List Edge) (hx : ∀ e ∈ xs, e ∈ edges (col A p)) :
      xs.flatMap (F.send B) = xs.flatMap (F.send D) :=
    List.flatMap_congr (fun e hm => send_change F e (ht _ (edge_mem hv hp hs (hx e hm)).1.le))
  refine ⟨h.shape.change he (ht _ le_rfl),?_,?_⟩
  · rw [← he,← ht _ le_rfl,h.output,hh _ (fun _ => id)]
  · rw [← he]
    intro i hi
    rw [h.start i hi, hh _ (fun _ h => List.mem_of_mem_take h)]

structure Block (F : Map) (A B : Mountain) (root w L : Nat) : Prop extends Region F A B root L where
  shift : F.dest = shiftParent root w
  initial : ∀ p, p < root → F.pos p = id
  old : ∀ p, p < root → p < L → col A p = col B p
  anchor : root < L → F.Anchor A B root

theorem Block.dest (h : F.Block A B root w L) (hp : root ≤ p) :
    F.dest p = p+w := by rw [h.shift,shiftParent,if_pos hp]

theorem Block.before (h : F.Block A B root w L) (hp : p < root) :
    F.dest p = p := by rw [h.shift,shiftParent,if_neg (not_le.mpr hp)]

theorem Block.change (h : F.Block A B root w L) (ha : MountainValid A) (hb : MountainValid B)
    (hs : L ≤ A.size) (he : Same A C k) (ht : Same B D (k+w)) (hk : k ≤ L) :
    F.Block C D root w k := by
  have hd (p : Nat) (hp : p < k) : F.dest p < k+w := by rw [h.shift,shiftParent]; split <;> omega
  have eq (p : Nat) (hp : p < k) := ht.at_col (hd p hp)
  constructor
  · constructor
    · exact fun p hp => (h.shape _ (hp.trans_le hk)).change (he.at_col hp) (eq p hp)
    · exact fun p a hp => h.positive p a (hp.trans_le hk)
    · intro p a hp i hi
      simp only [image,row,← eq p hp,← he.at_col hp] at hi ⊢
      exact h.literal _ a (hp.trans_le hk) i hi
    · intro p a hp i hi
      simp only [endpoint,row,← eq p hp,← he.at_col hp] at hi ⊢
      exact h.fixed _ a (hp.trans_le hk) i hi
    · exact fun p a hp => (h.copies p a (hp.trans_le hk)).change ha (by omega)
        (by omega) (he.at_col hp) (fun x l => eq x (by omega))
    · exact fun p hp => ht.lt (hd p hp) (h.bounded p (hp.trans_le hk))
  · exact h.shift
  · exact h.initial
  · intro p a hp
    rw [← he.at_col hp,← ht.at_col (show p < k+w by omega),h.old p a (hp.trans_le hk)]
  · intro hr
    have t := h.anchor (hr.trans_le hk)
    refine ⟨t.shape.change (he.at_col hr) (eq _ hr),?_,?_,?_⟩
    · simp only [image,row,← eq root hr,← he.at_col hr]
      exact t.same
    · rw [← he.at_col hr]
      exact fun i hi => ht.related hb (by omega) (hd _ hr) (t.ties _ hi)
    · rw [← he.at_col hr,← ht.at_col (show root < k+w by omega),t.base]

theorem stable_copy (hv : MountainValid A) (hp : 0 < p) (hs : p < A.size)
    (h : F.Shape A B p) (he : col A p = col B (F.dest p))
    (hd : ∀ x, x ≤ p → F.dest x = x) (hf : ∀ x, x ≤ p → F.pos x = id) : F.Copy A B p := by
  have aux (xs : List Edge) (hx : ∀ e ∈ xs, e ∈ edges (col A p)) : xs.flatMap (F.send B) = xs := by
    suffices xs.flatMap (F.send B) = xs.flatMap (fun e => [e]) by
      rw [this]; simp
    apply List.flatMap_congr
    rintro ⟨⟨x,i⟩,d⟩ hm
    have lt : x < p := (edge_mem hv hp hs (hx _ hm)).1
    simp [send,last,hd _ lt.le,hf _ lt.le]
  refine ⟨h,?_,?_⟩
  · rw [← he,aux _ (fun _ => id)]
  intro i hi
  rw [aux _ (fun _ h => List.mem_of_mem_take h)]
  simp only [hf _ le_rfl,id_eq,
    List.length_take,edges,List.length_map,List.length_tail,Array.length_toList]
  omega

theorem Block.copy_ne (h : F.Block A B root w L) (hv : MountainValid A) (hs : L ≤ A.size)
    (hp : p < L) (hn : p ≠ root) (pos : 0 < p) : F.Copy A B p := by
  rcases lt_or_gt_of_ne hn with lt|gt
  · exact stable_copy hv pos (by omega) (h.shape _ hp) (by rw [h.before lt,h.old p lt hp])
      (fun _ le => h.before (le.trans_lt lt)) (fun _ le => h.initial _ (le.trans_lt lt))
  exact h.copies _ gt hp

def ident : Map := ⟨id,fun _ => id⟩

theorem ident_block (hv : MountainValid A) (hs : L ≤ A.size) (root : Nat) :
    ident.Block A A root 0 L := by
  have sh (p : Nat) : ident.Shape A A p :=
    ⟨rfl,rfl,fun _ _ => Nat.lt_succ_self _,fun _ _ => rfl⟩
  refine ⟨⟨fun _ _ => sh _,fun _ h _ => Nat.zero_lt_of_lt h,
    fun _ _ _ _ _ => rfl,fun p _ _ i _ => ?_,fun p h l =>
      stable_copy hv (Nat.zero_lt_of_lt h) (l.trans_le hs) (sh _) rfl
        (fun _ _ => rfl) (fun _ _ => rfl),
      fun _ hp => hp.trans_le hs⟩,?_,fun _ _ => rfl,fun _ _ _ => rfl,
    fun _ => ⟨sh _,fun _ _ => rfl,fun _ _ => Related.refl _ _ _,rfl⟩⟩
  · simp [endpoint,last,ident]
  · funext p; simp [ident,shiftParent]

end Map

theorem Stage.block (b : Stage t hl n) :
    b.action.Block t.reduced b.out t.root.column b.shift t.reduced.size := by
  have he (p : Nat) (hp : p < t.reduced.size) : col b.out p = col t.reduced p := by
    simp only [col,b.state.base_ambient _ hp]
  have hs (i : Nat) (hi : i < (col t.reduced t.root.column).size) :
      b.action.image b.out t.root.column i = row t.reduced t.root.column i := by
    simp only [Map.image, row,b.boundary_col,b.root_pos]
    exact (Border.spec hl n hi).2
  constructor
  · refine ⟨b.shape,fun p h _ => by rw [b.dest h.le]; omega,?_,?_,
      fun p h hp => b.copy hp h,fun _ hp => b.dest_lt hp⟩
    · intro p le hp i hi
      rcases le.eq_or_lt with rfl|lt
      · exact hs i hi
      simp [Map.image,action,lt,shiftParent,not_le_of_gt lt,row,he _ hp]
    · intro p lt hp i hi
      simp [Map.endpoint,Map.last,action,lt,shiftParent,not_le_of_gt lt,row,he _ hp]
  · rfl
  · intro p lt; simp [action,lt]
  · exact fun p _ hp => (he p hp).symm
  · refine fun hr => ⟨b.root_shape,hs,?_,(he _ hr).symm⟩
    intro i hi
    rw [b.dest_root,b.root_pos]
    have hg : Same b.base b.out b.base.size := fun i h => (b.state.start_preserved i h).symm
    have hlt := RootRowsInColumn.column_lt b.state.boundary_rows
    exact hg.related b.state.start_valid (by unfold Stage.base; rw [← bound_col t hl n] at hlt; omega) hlt
      (boundary_related t hl n hi (Border.spec hl n hi).1 (Border.spec hl n hi).2)

end
end WyPto.Chain.Subdivision

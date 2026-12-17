import WyPto.Mountain.Transport
import OmegaY.Canonical.DecrementBuild

/-!
# The last column after lowering the last value (notes/06-k1.md, Lemma 4.1)

Let `before = M(front ++ [last])` and `after = M(front ++ [last - 1])` with `last > 1`.
By `build_decrement_columns` (Phyrion1343/WO-PTO-Lean), the last column of `after` keeps
every cell of the last column of `before` except its top, with the same rows and stored left
endpoints. So the two mountains agree on the columns left of `x = front.length`, and a node
of column `x` whose upper neighbour is not the top has the same stored parent in both.
-/

namespace WyPto.Mountain

open OmegaY OmegaY.Geometry OmegaY.Canonical OmegaY.Official

theorem decrementPrefix_append_getElem? {l tail : List Cell} {j : Nat}
    (hj : j + 1 < l.length) :
    (decrementPrefix l ++ tail)[j]? = l[j]?.map decCell := by
  have hlen : j < (decrementPrefix l).length := by
    simp only [decrementPrefix, List.length_map, List.length_dropLast]
    omega
  rw [List.getElem?_append_left hlen]
  simp only [decrementPrefix, List.getElem?_map, List.getElem?_dropLast]
  rw [if_pos (by omega)]

/-- Lowering the last value: the mountains agree left of the last column, and a node of the
last column whose upper neighbour is not the top keeps its stored parent. -/
theorem decrement_agree {front : List Nat} {last : Nat} {before after : Mountain}
    (hBefore : build (front ++ [last]) = .ok before)
    (hAfter : build (front ++ [last - 1]) = .ok after) (hlast : 1 < last) :
    Classification.AgreeBelow before after front.length ∧
      ∀ i : Nat, (Reserve.cell? before ⟨front.length, i + 2⟩).isSome →
        Reserve.rawParent after ⟨front.length, i⟩ =
          Reserve.rawParent before ⟨front.length, i⟩ := by
  obtain ⟨left, oldColumn, newColumn, tail, _, _, _, hb, ha, hsize, hlist, _, _⟩ :=
    build_decrement_columns hBefore hAfter hlast
  subst hb ha
  refine ⟨?_, ?_⟩
  · intro c hc
    have hc' : c < left.size := by omega
    simp [Array.getElem?_push, Nat.ne_of_lt hc']
  · intro i hi
    have hb : (left.push oldColumn)[front.length]? = some oldColumn := by
      simp [← hsize]
    have ha : (left.push newColumn)[front.length]? = some newColumn := by
      simp [← hsize]
    simp only [Reserve.cell?, hb, Option.bind_eq_bind, Option.bind_some] at hi
    have hi2 : i + 2 < oldColumn.size := by
      rcases h : oldColumn[i + 2]? with _ | c
      · rw [h] at hi; cases hi
      · exact (Array.getElem?_eq_some_iff.mp h).1
    have hnew : newColumn[i + 1]? = oldColumn[i + 1]?.map decCell := by
      rw [← Array.getElem?_toList, hlist, decrementPrefix_append_getElem?
        (by simp only [Array.length_toList]; omega), Array.getElem?_toList]
    simp only [Reserve.rawParent, hb, ha, Option.bind_eq_bind, Option.bind_some, hnew]
    rcases oldColumn[i + 1]? with _ | c
    · rfl
    · rfl

end WyPto.Mountain

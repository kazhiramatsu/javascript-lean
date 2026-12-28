import ObjectIteratorIndexedStep

/-!
Prototype search includes inherited properties and absent
indices. An accessor is outside this pure read path. Numeric
lengths are converted by ToLength on every live request.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Indexed
variable {S : Type}


def read (h : Heap S) (i : ObjectId) (k : Key) : Option Value := do
  match ← search h i k h.nodes.length with
  | none => return .undef
  | some ⟨_,.data v _ _ _⟩ => return v
  | _ => none

theorem get_data {h : Heap S} {i k v} (ok : read h i k = some v) (call : Calls S) :
    Get call h i k (.object i) h.nodes.length (.normal v,h) := by
  obtain ⟨hit,path,eq⟩ := Assign.bind_some_iff.mp ok
  cases hit with
  | none =>
    cases eq
    exact ⟨_,search_iff.mpr path,.absent⟩
  | some hit =>
    obtain ⟨_,d⟩ := hit
    cases d with
    | data => cases eq;exact ⟨_,search_iff.mpr path,.data⟩
    | accessor => cases eq

def size (h : Heap S) (i : ObjectId) : Option Nat := do
  let .primitive (.number n) ← read h i Assign.lengthKey | none
  return ArraySearch.toLength (ArraySearch.truncate n)

theorem measured {h : Heap S} {i n} (ok : size h i = some n) :
    ∃ x, (∀ call, Get call h i Assign.lengthKey (.object i) h.nodes.length
          (.normal (.primitive (.number x)),h)) ∧
      n = ArraySearch.toLength (ArraySearch.truncate x) ∧ n ≤ ArraySearch.limit := by
  obtain ⟨v,path,eq⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | primitive d =>
    cases d with
    | number x =>
      cases eq
      exact ⟨x,get_data path,rfl,ArraySearch.length_bounded _⟩
    | _ => cases eq
  | _ => cases eq

def plain (p : Layout) : Ops S where
  proto := p
  length w i := (size w.heap i).map fun n => (n,w)
  element w i n := (read w.heap i (Assign.indexKey n)).map fun v => (v,w)

theorem plain_length {p} {w t : World S} {i n}
    (ok : (plain p).length w i = some (n,t)) :
    t = w ∧ size w.heap i = some n ∧ n ≤ ArraySearch.limit := by
  obtain ⟨_,hit,eq⟩ := Assign.map_some ok
  cases eq
  obtain ⟨_,_,_,bound⟩ := measured hit
  exact ⟨rfl,hit,bound⟩

theorem plain_element {p} {w t : World S} {i n v}
    (ok : (plain p).element w i n = some (v,t)) (call : Calls S) :
    t = w ∧ Get call w.heap i (Assign.indexKey n) (.object i) w.heap.nodes.length
      (.normal v,w.heap) := by
  obtain ⟨_,hit,eq⟩ := Assign.map_some ok
  cases eq
  exact ⟨rfl,get_data hit call⟩

/-- In 2025 the counter increment follows the yield. We encode the
cursor at the beginning of the following request, after that increment.
The element is read before the increment. -/
def resume25 (p : Layout) (w : World S) : Option (Answer S) :=
  match w.cursor.source with
  | none => some (finish p w)
  | some i => do
    let n ← size w.heap i
    if w.cursor.index < n then
      let (v,t) ← select (plain p) i w.cursor.index w w.cursor.kind
      let (id,u) := emit p t v false
      return (id,advance u w.cursor.index)
    else return finish p (stopped w)

theorem before_or_after (p : Layout) (w : World S) (i n : Nat) (k : Kind) :
    (do
      let (v,t) ← select (plain p) i n w k
      let (id,u) := emit p t v false
      return (id,advance u n)) =
    (do
      let (v,t) ← select (plain p) i n (advance w n) k
      return emit p t v false) := by
  cases k with
  | key => rfl
  | value | entry =>
    unfold select
    dsimp only [plain,advance]
    cases read w.heap i (Assign.indexKey n) <;> rfl

theorem pure_editions (p : Layout) (w : World S) : resume25 p w = next (plain p) w := by
  unfold resume25 next
  cases w.cursor.source with
  | none => rfl
  | some a =>
    dsimp only [plain]
    cases hit : size w.heap a with
    | none => rfl
    | some n =>
      obtain ⟨_,_,_,bound⟩ := measured hit
      dsimp only [Option.map,Bind.bind,Option.bind]
      rw [perform,ite_eq_left bound]
      by_cases within : w.cursor.index < n
      · rw [ite_eq_left within,ite_eq_left within]
        exact before_or_after p w a w.cursor.index w.cursor.kind
      · rw [ite_eq_right within,ite_eq_right within];rfl

theorem pure_step {p} {w : World S} {out} :
    resume25 p w = some out ↔ Step (plain p) w out := by
  rw [pure_editions,step_iff]

end Indexed

end JsProof.Objects.Iteration

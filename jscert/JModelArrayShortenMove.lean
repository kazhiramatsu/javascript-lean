import JModelArrayRangeWalk
import Test262ArrayShorten

/-!
A copyWithin movement uses the current property chain at the source.
A hole without inherited data causes deletion at the destination. Such
a deletion can expose a destination property on the prototype. A copied
value can instead grow the shortened receiver.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ShortenMove
open Objects
open Test262.ArrayShorten (Memory Fixture ops edit base)
open Arrays.Shorten (Row cell)
open Assign (indexKey lengthKey)
variable {h : Memory} {i j : Nat}

def moved (r : Row) (i j : Nat) :=
  match r.find i with
  | none => r.erase j
  | some v => r.put j v

theorem hole {r : Row} (missing : r.find i = none) :
    (moved r i j).own j = none ∧ (moved r i j).find j = cell r.parent j ∧
      (moved r i j).size = r.size := by
  rw [moved,missing]
  exact r.delete j

theorem present {r : Row} {v} (found : r.find i = some v) :
    (moved r i j).find j = some v ∧ (moved r i j).size = max r.size (j+1) := by
  rw [moved,found]
  exact r.write j v

theorem probe (s : Fixture) (small : i < Arrays.maxLength) :
    ArrayEdit.probe (edit s) h 0 i = some (.normal (h.extra.find i),h) := by
  have has : (edit s).base.has h 0 (indexKey i) = some (.normal (h.extra.find i).isSome,h) := by
    change (do
      let k ← (indexKey i).arrayIndex
      return (Objects.Completion.normal (h.extra.find k).isSome,h)) = _
    rw [Arrays.indexKey_parses small]
    rfl
  cases hit : h.extra.find i with
  | none =>
    rw [hit] at has
    exact ArrayEdit.absent has
  | some v =>
    rw [hit] at has
    apply ArrayEdit.present has
    change (if indexKey i = lengthKey then
        some (Objects.Completion.normal (CountedLoop.value h.extra.size),h)
      else do
        let k ← (indexKey i).arrayIndex
        return (Objects.Completion.normal (h.extra.read k),h)) = _
    rw [ite_eq_right (Arrays.indexKey_not_length small),Arrays.indexKey_parses small]
    change some (Objects.Completion.normal ((h.extra.find i).getD .undef),h) = _
    rw [hit]
    rfl

theorem live (s : Fixture) (small : i < Arrays.maxLength) (fit : j < Arrays.maxLength) :
    ArrayRange.Action.perform (ops s) h (.edit (.move 0 i j)) =
      some (.normal (),{h with extra := moved h.extra i j}) := by
  have inspected := probe (h := h) s small
  rw [ArrayRange.Action.perform,moved,show (ops s).edit = edit s from rfl]
  cases hit : h.extra.find i with
  | none =>
    rw [hit] at inspected
    rw [ArrayEdit.move_hole inspected (j := j)]
    change (do
      let k ← (indexKey j).arrayIndex
      return (Objects.Completion.normal (),{h with extra := h.extra.erase k})) = _
    rw [Arrays.indexKey_parses fit]
    rfl
  | some v =>
    rw [hit] at inspected
    rw [ArrayEdit.move_value inspected (j := j)]
    change (do
      let k ← (indexKey j).arrayIndex
      return (Objects.Completion.normal (),{h with extra := h.extra.put k v})) = _
    rw [Arrays.indexKey_parses fit]
    rfl

end JsProof.JSCert.Registered.ShortenMove

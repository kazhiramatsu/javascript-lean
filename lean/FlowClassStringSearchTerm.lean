import FlowClassStringSeries
import Test262StringSearch

/-! A distinction between the script checker and its semantic witness.
    The checker conservatively bounds the sum. Expands instead requires
    that the sum is exactly representable in binary64. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringSearch.SearchFlow
open Objects
open Flow.Linear (effect sequence fetch insist machine emit expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open StringScripts (World Argument Statement initial)
open StringScripts.StringFlow (Code plain plain_models)

inductive Domain where
  | bounded
  | precise

def accepted (n : Int) : Domain → Bool
  | .bounded => decide (n.natAbs ≤ 2^53)
  | .precise => decide ((Number.ofInt n).finiteUnits =
      some (decide (n < 0),n.natAbs*2^1074))

def readLength (d : Domain) (c : LengthCall) (v : Objects.Value) : Option Statement :=
  match v with
  | .primitive (.text s) =>
    let z := amount s c.offset
    if s.length ≤ 9007199254740991 ∧ c.offset.natAbs ≤ 2^53 ∧ accepted z d then
      some (c.apply z)
    else none
  | _ => none

def reduce (d : Domain) (h : World) : Term → Option Statement
  | .plain s => some s
  | .length c => (h.extra.read c.variableName).bind (readLength d c)

def term (d : Domain) : Term → Code Statement
  | .plain s => .done s
  | .length c => .read fun h =>
    fetch (h.extra.read c.variableName) fun v => fetch (readLength d c v) .done

theorem term_effect (d x h) : Reads h (term d x) (reduce d h x) := by
  cases x with
  | plain => rfl
  | length c =>
    rw [Reads,term,effect,reduce]
    cases h.extra.read c.variableName with
    | none => rfl
    | some v =>
      rw [Option.bind_some]
      change effect (fetch (readLength d c v) .done) h = _
      cases readLength d c v <;> rfl

theorem bounded_eq (x h) : reduce .bounded h x = expand h x := by
  cases x with
  | plain => rfl
  | length c =>
    rw [reduce,expand]
    cases h.extra.read c.variableName with
    | none => rfl
    | some v =>
      rcases v with (_|_|_|_|_|s)|_|_ <;> try rfl
      dsimp only [Option.bind_eq_bind,Option.bind_some,readLength]
      split
      next ok => exact (ite_eq_left ⟨ok.1,ok.2.1,of_decide_eq_true ok.2.2⟩).symm
      next bad => exact (ite_eq_right (fun h => bad ⟨h.1,h.2.1,decide_eq_true h.2.2⟩)).symm

theorem precise_iff {h x s} : reduce .precise h x = some s ↔ Expands h x s := by
  constructor
  · cases x with
    | plain => intro eq;cases eq;exact .plain
    | length c =>
      intro ok
      obtain ⟨v,read,selected⟩ := Assign.bind_some_iff.mp ok
      rcases v with (_|_|_|_|_|units)|_|_ <;> try cases selected
      dsimp only [readLength] at selected
      split at selected
      next guard =>
        cases selected
        exact .length read guard.1 guard.2.1 (of_decide_eq_true guard.2.2)
      next => cases selected
  · intro ok
    cases ok with
    | plain => rfl
    | length read len off exactN =>
      rw [reduce,read,Option.bind_some,readLength]
      exact ite_eq_left ⟨len,off,decide_eq_true exactN⟩

end JsProof.Test262.StringSearch.SearchFlow

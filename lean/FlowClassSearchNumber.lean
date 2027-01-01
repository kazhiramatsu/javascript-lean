import FlowClassSearchAccess

/-! Only singleton arrays in this realm require a property read to
    determine their offset. Conversion keeps the caller's heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SearchScripts.SearchFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Commands (receipt)
open Objects.ArraySearch (Request Offset truncate)

private def single : V → Option (Objects.Completion Offset)
  | .primitive (.number n) => do
    let _ ← NumberText.render n
    return .normal (truncate n)
  | .primitive (.text s) => (stringOffset s).map Objects.Completion.normal
  | .primitive .undef | .primitive .null | .primitive (.flag _) => some (.normal (.natural 0))
  | .symbol _ => some .typeError
  | _ => none

def numberObject (i : ObjectId) : Code (Objects.Completion Offset) :=
  .read fun h =>
  if let some (_,wrapped) := h.extra.wrappers.find? (fun p => p.1 == i) then
    fetch (scalarOffset wrapped) .done
  else fetch (h.node i) fun o =>
    if !ArrayScripts.isArray h i then .done (.normal (.natural 0))
    else fetch (Arrays.lengthOf o) fun
      | (0,_) => .done (.normal (.natural 0))
      | (1,_) => (isolate h (value i (Assign.indexKey 0))).bind fun result =>
          fetch (single result.1) .done
      | _ => .blocked "multi-element array offset"

theorem object_read (i h) :
    Reads h (numberObject i) (objectOffset h i) := by
  rw [Reads,numberObject,effect,objectOffset]
  cases h.extra.wrappers.find? (fun p => p.1 == i) with
  | some pair =>
    obtain ⟨_,d⟩ := pair
    exact Reads.take (scalarOffset d)
  | none =>
    apply Reads.fetch
    intro o
    cases ArrayScripts.isArray h i with
    | false => rfl
    | true =>
      apply Reads.fetch
      rintro ⟨_|(_|n),w⟩
      · rfl
      · apply Reads.bind (show Reads h (isolate h (value i (Assign.indexKey 0)))
            (ArrayScripts.read h i (Assign.indexKey 0)) from by
              unfold Reads
              rw [Flow.Linear.isolate_eq,value_effect])
        rintro ⟨v,t⟩
        exact Reads.take (single v)
      · rfl

def number : V → Code (Objects.Completion Offset)
  | .object i => numberObject i
  | .primitive d => fetch (scalarOffset d) .done
  | .symbol _ => .done .typeError

theorem number_effect (v h) : effect (number v) h = convert h v := by
  cases v with
  | object i => exact object_read i h
  | primitive d => exact Reads.take _
  | symbol => rfl

def methods : Flow.IndexSearch.Methods State Empty Empty where
  box := wrapped
  get := load
  has := has
  convert := number

theorem models : Flow.IndexSearch.Models machine methods ops := by
  constructor
  · intro v h a t
    rw [Flow.Linear.runs_iff,methods,wrapped_effect]
    rfl
  · intro i k h a t
    rw [Flow.Linear.runs_iff,methods,load_effect]
    rfl
  · intro i k h a t
    rw [Flow.Linear.runs_iff,methods,has_effect]
    rfl
  · intro v h a t
    rw [Flow.Linear.runs_iff,methods,number_effect]
    rfl

end JsProof.Test262.SearchScripts.SearchFlow

import FlowAnnexIterationKeys
import FlowClassOrdinaryGet
import FlowLinearSnapshot
import Test262ForOfArraySteps

/-!
Array values are obtained by ordinary Get. Calling a getter preserves
its heap and exceptional result. Array keys skip Get, and an exhausted
cursor performs no property access.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexIteration
open Objects Flow.Linear
open Values (Text)
open AnnexEvalComposition (Trace)
variable {S H : Type} {s t : S} {h : Heap H}


open ForOf.Sparse (Method Store realm calls receiver item)
open Objects.Assign (indexKey)

def fire (call : Calls H) : Flow.OrdinaryAccess.Dispatcher H Empty Empty :=
  fun fn self args => .read fun h =>
    let result := call fn self args h
    .write result.2 (.done result.1)

theorem models (call : Calls H) :
    Flow.OrdinaryAccess.Dispatches machine (fire call) call := by
  intro fn self args h c t
  rw [runs_iff]; exact Iff.rfl

def read (call : Calls H) (i : ObjectId) (k : Key) (v : Objects.Value) (fuel : Nat) :=
  Flow.OrdinaryAccess.get (fire call) i k v fuel

theorem read_eq (call : Calls H) (i : ObjectId) (k : Key) (v : Objects.Value)
    (fuel : Nat) (h : Heap H) :
    effect (read call i k v fuel) h = Objects.get call h i k v fuel :=
  implementation_eq (Flow.OrdinaryAccess.get_iff (models call) ..) h

theorem read_iff {call : Calls H} {i k v fuel c t} :
    Trace (read call i k v fuel) h c t ↔ Get call h i k v fuel (c,t) := by
  rw [Trace,trace_iff,read_eq,get_iff]

def pull (m : Method) (o : Object) (i : Nat) : Code Store ForOf.Sparse.Result :=
  fetch (Arrays.lengthOf o) fun len =>
    if i < len.1 then
      if m.key then .done (.value (ForOf.Sparse.number i))
      else (read calls 0 (indexKey i) receiver 3).bind fun
        | .normal v => .done (item m i v)
        | .typeError => .done .typeError
        | .throwValue e => .done (.raised e)
    else .done .done

theorem pull_eq (m : Method) (o : Object) (i : Nat) :
    effect (pull m o i) (realm o) = ForOf.Sparse.step m o i := by
  rw [pull,ForOf.Sparse.step]
  apply lookup_eq
  intro len
  split
  · split
    · rfl
    · rw [sequence,read_eq]
      cases Objects.get calls (realm o) 0 (indexKey i) receiver 3 with
      | none => rfl
      | some pair =>
        obtain ⟨c,w⟩ := pair
        cases c <;> rfl
  · rfl

theorem pull_iff {m o i result after} :
    Trace (pull m o i) (realm o) result after ↔ ForOf.Sparse.Pull m o i (result,after) := by
  rw [Trace,trace_iff,pull_eq,ForOf.Sparse.step_iff]

end JsProof.Test262.AnnexIteration

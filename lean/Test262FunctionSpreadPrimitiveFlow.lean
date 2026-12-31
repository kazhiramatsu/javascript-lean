import Test262FunctionSpreadPrimitiveRealm

/-! Only the failing iterator acquisition step is visible. The semantic theorem fixes the original receiver, empty method argument list, and no target call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionSpreadPrimitive
open Objects
open Values (Datum Text)


open Iteration
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason)

def attempt (v : V) :=
  SpreadAbort.apply (ops v) 1 sym realm 2 (target v)

def Aborted (v : V) :=
  SpreadAbort.Returned (ops v) 1 sym realm realm observed 2 v ∧
  Spread.Expands (SpreadAbort.operations (ops v) 1 sym) realm
    ⟨.abrupt .iterator (some .typeError),observed,[]⟩ ∧
  attempt v = some (.typeError,observed) ∧
  observed.extra = [⟨2,.object 1,[]⟩] ∧ observed.nodes = realm.nodes

theorem aborted {v} (bad : SpreadAbort.NonObject v) : Aborted v :=
  let r := yielded bad
  let h := SpreadAbort.before_call r
  ⟨r,h.1,h.2 2 (target v),rfl,rfl⟩

def caught (v : V) (typeError : Bool) :=
  match attempt v with
  | some (.typeError,_) => typeError
  | _ => false

theorem caught_iff {v} (bad : SpreadAbort.NonObject v) (typeError : Bool) :
    caught v typeError = true ↔ typeError = true ∧ Aborted v := by
  have h := aborted bad
  rw [caught,h.2.2.1]
  exact ⟨fun wanted => ⟨wanted,h⟩,fun ok => ok.1⟩

end JsProof.Test262.FunctionSpreadPrimitive

import FlowTypedSearchHooks

/-!
Omission is distinct from explicit undefined. BigInt and symbol
arguments throw before the indexed scan. Concrete arguments have
unique conversion plans even when the captured length is zero and the
search will leave the plan unused.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSearchComposition
open Objects Flow.Linear
open Objects.TypedArrays.Search (Input Backing SnapshotOf Invoked Faithful Matched observe)
open ArraySearch (Method Window Offset Query Trail)
open DataViewFlow (Trace)
variable {S A : Type} {q : Query A} {r : TypedArrays.Search.Read} {h t : Heap A}
  {log : Trail A} {p : Input S} {d : Backing S A} {s u : S} {i : Option Nat}
open TypedSearch
open TypedArrayIndex (Snapshot)
open ByteConversions (Column)
variable {cb : Call} {a : Snapshot} {col : Column} {cs ds : List Call}
  {host : Bool} {origin : From} {response : Response}


def offset (cap : TypedArrays.Capacity) : From → OffsetPlan Bool
  | .absent => .done (.normal none)
  | .literal (.big _) | .symbol => .done .typeError
  | .literal d => fetch (ArrayScripts.primitiveNumber d) fun n =>
      .done (.normal (some (ArraySearch.truncate n)))
  | .returning n => valueOf n
  | .poison => hook cap none
  | .detach => hook cap (some 0)

theorem offset_eq (cap : TypedArrays.Capacity) (x : From) :
    effect (offset cap x) false = x.plan := by
  cases x with
  | absent | symbol => rfl
  | poison => exact poison_eq _
  | detach => exact detach_eq _
  | returning => exact valueOf_eq _
  | literal d =>
    cases d with
    | big => rfl
    | _ =>
      rw [offset,From.plan,Flow.Linear.lookup]
      rfl
      all_goals intro z bad; cases bad

theorem planned (ok : Converted origin response) : origin.plan = some response := by
  cases ok with
  | numeric value =>
    rename_i d n
    cases d with
    | big => cases value
    | _ =>
      rw [From.plan,value]
      rfl
      all_goals intro z bad; cases bad
  | _ => rfl

theorem offset_iff {cap : TypedArrays.Capacity} :
    Trace (offset cap origin) false response.1 response.2 ↔ Converted origin response := by
  rw [Trace,trace_iff,offset_eq]
  exact ⟨converted,planned⟩

end JsProof.Test262.TypedSearchComposition

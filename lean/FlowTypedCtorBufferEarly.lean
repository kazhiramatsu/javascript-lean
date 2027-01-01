import FlowTypedCtorBufferHistory
import FlowTypedArrayVisitsTable

/-!
Primitive constructor errors happen before prototype resolution. The
poisoned getter remains available as a control, but a failed entry
gate cannot run it. The same argument works for any continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedCtorBufferComposition
open Objects TypedArrays Flow.Linear TypedCtorBuffer
open TypedArrayFamily (Features Factory Visits address)
open TypedArrayStates (bufferId targetId)
open TypedArrays.Region (Fault Constructed)
open TypedRegionComposition (Answer)
open DataViewFlow (Trace)
variable {host : Bool} {s t u : State} {e : Element} {b : Backing} {c : Call}
  {q : Claim} {out : Answer} {x : Check} {xs ys : List Check} {p : TypedCtorBuffer.Program}
  {strict : Bool}


open TypedArrays.Entry (First Path Enter gate gate_iff)
abbrev Attempt := First × Name

def reject (i : ObjectId) (a : Attempt) : Code Unit Unit :=
  match gate (some i) a.1 with
  | .error why => Flow.Linear.require (why = a.2.cause) (.done ())
  | .ok _ => .blocked "entry gate did not reject argument"

theorem reject_iff {i : ObjectId} {a : Attempt} :
    Trace (reject i a) () () () ↔ Skipped i a := by
  rw [Trace,Flow.VM.execution_iff,reject,← failed_iff,failed]
  cases gate (some i) a.1 with
  | ok path =>
    constructor
    · intro bad; cases bad
    · intro bad; cases bad
  | error why =>
    dsimp only
    rw [require_iff,decide_eq_true_eq]
    exact and_iff_left .done

theorem before_lookup {i : ObjectId} {a : Attempt} (ran : Trace (reject i a) () () ())
    {S R : Type} (h : Heap S) (next : Path → Heap S → Except DataViews.Error R × Heap S) :
    Entry.proceed (some i) a.1 h next = (.error a.2.cause,h) :=
  Entry.early (reject_iff.mp ran).entered h next

def poisoned (n : Name) : Code Unit Unit := reject TypedCtorProto.targetId (.symbol 0,n)

theorem poisoned_iff {n : Name} : Trace (poisoned n) () () () ↔ Early n :=
  ⟨fun ok => ⟨TypedCtorProto.Target.setup _,reject_iff.mp ok,TypedCtorProto.failure.1⟩,
    fun ok => reject_iff.mpr ok.2.1⟩

def sizes (e : Element) (args : List Attempt) : Code Unit Unit :=
  (TypedArrayVisits.visit (reject (address .constructor e)) args).bind fun _ => .done ()

theorem sizes_iff {args : List Attempt} :
    Trace (sizes e args) () () () ↔ ∀ a ∈ args, Skipped (address .constructor e) a := by
  rw [Trace,sizes,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,⟨⟩,first,_⟩
    have all := (TypedArrayVisits.visit_iff.mp (Flow.VM.execution_iff.mpr first)).2
    exact fun a mem => reject_iff.mp (all a mem)
  · intro all
    exact ⟨args,(),Flow.VM.execution_iff.mp (TypedArrayVisits.visit_iff.mpr
      ⟨rfl,fun a mem => reject_iff.mpr (all a mem)⟩),.done⟩

end JsProof.Test262.TypedCtorBufferComposition

import FlowTypedCallbackCursor

/-! Interpret the same heap and the complete invocation log in both
directions. The direct typed-array read has no numeric-key size premise. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Callback.Typed
open Profile (Store)
open Objects.ArrayCallback (Event Progress Control Trail Transition nextStep)
open Objects.TypedArrays.Callback (Traversal)
open Observation (exit record)
variable {S F : Type}

def Trace (body : Entry.Body S F) (fn : F) (read : Read S) (q : Method S)
    (h : Store S) (out : Trail S) : Prop :=
  VM.Trace (Entry.machine body).expand
    (VM.start (walk fn read q q.loop.begin 0 q.length) ⟨h,[]⟩)
    (VM.start (.done out.result) ⟨out.heap,out.events.reverse⟩)

variable {body : Entry.Body S F} {fn : F} {q : Method S} {read : Read S}
  {h : Store S} {out other : Trail S}

theorem equal (same : out.result = other.result)
    (state : (⟨out.heap,out.events.reverse⟩ : Profile.State S) =
      ⟨other.heap,other.events.reverse⟩) : out = other := by
  have eq := congrArg Profile.State.heap state
  have rev := congrArg List.reverse (congrArg Profile.State.log state)
  change out.events.reverse.reverse = other.events.reverse.reverse at rev
  rw [List.reverse_reverse,List.reverse_reverse] at rev
  change out.heap = other.heap at eq
  cases out; cases other
  dsimp only at same eq rev
  cases same; cases eq; cases rev; rfl

theorem trace_iff (ok : Supports body fn read q) :
    Trace body fn read q h out ↔ Traversal q h q.loop.begin 0 out := by
  rw [Trace,VM.execution_iff]
  constructor
  · intro run
    obtain ⟨other,ran,same,post⟩ := walk_sound ok (Nat.zero_add _) run
    rw [List.append_nil] at post
    rw [equal same.symm post]
    exact ran
  · intro ran
    have got := walk_complete (log := []) ok (Nat.zero_add _) ran
    rw [List.append_nil] at got
    exact got

theorem Trace.unique (left : Trace body fn read q h out)
    (right : Trace body fn read q h other) : out = other := by
  rw [Trace,VM.execution_iff] at left right
  obtain ⟨same,post⟩ := left.deterministic right
  exact equal same post

end JsProof.Flow.Callback.Typed

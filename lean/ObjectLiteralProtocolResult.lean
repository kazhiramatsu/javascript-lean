import ObjectLiteralProtocolReturn

/-! Check the actual terminal text and the complete call log. Each
successful coercion must follow the matching arrow immediately. This
prevents extra calls or reuse of an earlier return object from passing. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralProtocol
open Values (Text Number)
open Strings
open Occurrence (At)
open Replacement (Matches expand)
open LiteralCursor (heap)
open LiteralMatrix (Source)
open Strings.Protocol (Input Edition)

def Own.observed (mode : Own) (i : ObjectId) :=
  match mode with
  | .stringMethod => Event.ownCall i (i+1)
  | .valueMethod => Event.inherited i

def events (mode : Own) (s q : Text) : Nat → List Nat → Log → Log
  | _,[],log => log
  | i,k::rest,log =>
    events mode s q (i+2) rest
      (mode.observed i :: .arrow i ((LiteralCallback.job 2 s q).args k) :: log)

def observe (mode : Own) (s q expected : Text) (t : Functional.Trace Log) :=
  let sites := Replacement.positions .all s q
  decide (t.result = .normal expected ∧ t.attempted = sites ∧
    t.heap.extra = events mode s q start.nodes.length sites [] ∧
    t.heap.nodes.length = start.nodes.length + sites.length * 2)

def check (mode : Own) (s q expected : Text) : Bool :=
  match Replacement.dispatch .es2025 (actions mode) (all s q (.object 2)) start with
  | some t => observe mode s q expected t
  | none => false

def Returned (mode : Own) (s q expected : Text) : Prop :=
  ∃ h, Replacement.Dispatched .es2025 (actions mode) (all s q (.object 2)) start
    ⟨.normal expected,h,Replacement.positions .all s q⟩ ∧
  h.extra = events mode s q start.nodes.length (Replacement.positions .all s q) [] ∧
  h.nodes.length = start.nodes.length + (Replacement.positions .all s q).length * 2

theorem returned {mode : Own} {s q expected : Text} :
    check mode s q expected = true ↔ Returned mode s q expected := by
  constructor
  · intro ok
    unfold check at ok
    split at ok
    next t ran =>
      obtain ⟨result,h,sites⟩ := t
      obtain ⟨a,b,log,shape⟩ := of_decide_eq_true ok
      dsimp only at a b log shape
      subst result sites
      exact ⟨h,Replacement.dispatch_iff.mp ran,log,shape⟩
    next => cases ok
  · rintro ⟨h,done,log,shape⟩
    rw [check,Replacement.dispatch_iff.mpr done]
    exact decide_eq_true ⟨rfl,rfl,log,shape⟩

end JsProof.Objects.LiteralProtocol

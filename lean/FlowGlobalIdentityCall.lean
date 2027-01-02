import FlowGlobalIdentityCell

/-!
An empty argument list still checks the target. The ordinary global
object has no call or construct capability. Keep the arbitrary enabled
branches to make the scope of that assumption explicit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalIdentityComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Heap Object Key ObjectId Calls)
open Values (Text)
open Constants (Identity Addresses)
open GlobalVisibility (Store ObjectAt varKey ascii)
open GlobalVisibilityComposition (Hook define define_eq)
open GlobalIdentity (V Own Wrote Restored setup Intrinsic Form Same Visible standardIds variableKey)
open GlobalPrimitive (num)
open FunctionNewComposition (read read_iff put put_iff)
variable {S : Type} {w u : Heap S} {k q : Key} {v old : V} {i : ObjectId} {rhs : V}
  {strict onlyStrict : Bool} {call : Hook} {h t : Store} {p : Script}
  {out : Objects.Completion V} {keys : List Text} {slot : Identity → ObjectId}

open Objects.Invocation (Operations)
open Objects.CallSequence (Constructors)
open GlobalIdentity (ordinaryCalls ordinaryNews unbound Disabled)

def dispatch (ops : Operations S) (i : ObjectId) : Action S := .read fun h =>
  if ops.callable h i then fetch (ops.call h i .undef []) fun
    | (out,t) => .write t (.done out)
  else .done .typeError

theorem dispatch_eq (ops : Operations S) (h : Heap S) (i : ObjectId) :
    effect (dispatch ops i) h = Objects.CallSequence.dispatch ops h
      (Objects.CallSequence.reference (GlobalIdentity.target i) .undef) [] := by
  change _ = Objects.Invocation.apply ops h .undef [] (.object i)
  rw [dispatch,effect,Objects.Invocation.apply]
  cases ops.callable h i with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl]
    cases ops.call h i .undef [] with
    | none => rfl
    | some x => cases x; rfl

def construct (ops : Constructors S) (i : ObjectId) : Action S := .read fun h =>
  if ops.enabled h i then fetch (ops.build h i [] i) fun
    | (out,t) => .write t (.done (out.map Objects.Value.object))
  else .done .typeError

theorem construct_eq (ops : Constructors S) (h : Heap S) (i : ObjectId) :
    effect (construct ops i) h =
      (Objects.CallSequence.construct ops h (GlobalIdentity.target i) []).map
        (Objects.Outcome.map Objects.Value.object) := by
  change _ = (Objects.CallSequence.allocate ops h [] (.object i)).map _
  rw [construct,effect,Objects.CallSequence.allocate]
  cases ops.enabled h i with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl]
    cases ops.build h i [] i with
    | none => rfl
    | some x => cases x; rfl

def attempt (i : ObjectId) : Form → Action (Option Text)
  | .call => dispatch ordinaryCalls i
  | .newWithParens | .newWithoutParens => construct ordinaryNews i

theorem attempt_eq (form h) :
    effect (attempt 0 form) h = GlobalIdentity.attempt form h := by
  cases form with
  | call => exact dispatch_eq ..
  | _ => exact construct_eq ..

def alias (call : Hook) (strict : Bool) (form : Form) : Code Store V :=
  (put call 0 (varKey "global") ((Objects.TopLevel.Goal.script strict).thisValue 0) 1).bind fun _ =>
    (read call 0 (varKey "global") 1).bind fun
    | .object i => (attempt i form).bind fun out => require (out = .typeError) (.done .undef)
    | _ => .blocked "the saved target is not an object"

theorem alias_iff {form} :
    Trace (alias call strict form) unbound v t ↔ v = .undef ∧
      Wrote unbound 0 (varKey "global") ((Objects.TopLevel.Goal.script strict).thisValue 0) true false t ∧
      GlobalIdentity.Reads t (ascii "global") (.object 0) ∧
      GlobalIdentity.attempt form t = some (.typeError,t) ∧ Disabled form t := by
  have produces {w : Store}
      (saved : Wrote unbound 0 (varKey "global") ((Objects.TopLevel.Goal.script strict).thisValue 0)
        true false w)
      (reads : GlobalIdentity.Reads w (ascii "global") (.object 0))
      (thrown : GlobalIdentity.attempt form w = some (.typeError,w)) :
      Trace (alias call strict form) unbound .undef w := by
    have attemptRun : Trace (attempt 0 form) w .typeError w :=
      trace_iff.mpr ((attempt_eq _ _).trans thrown)
    refine then_iff.mpr ⟨_,put_iff.mpr (saved.write call),bind_iff.mpr ⟨_,_,read_iff.mpr (reads call),?_⟩⟩
    exact bind_iff.mpr ⟨_,_,attemptRun,trace_iff.mpr rfl⟩
  constructor
  · intro ran
    obtain ⟨_,wrote,lookup,raised,disabled⟩ := GlobalIdentity.disabled form strict
    obtain ⟨rfl,rfl⟩ := AnnexEvalComposition.unique ran (produces wrote lookup raised)
    exact ⟨rfl,wrote,lookup,raised,disabled⟩
  · rintro ⟨rfl,wrote,lookup,raised,_⟩
    exact produces wrote lookup raised

end JsProof.Test262.GlobalIdentityComposition

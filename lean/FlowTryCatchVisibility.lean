import FlowTryCatchDeclaration
import Test262TryCatchVisibility

/-!
Capture the thrown object in a fresh frame and check one of its
fields. A second protected read happens only after restoring the
outer scope and resetting the observation bit. Its handler verifies
the actual ReferenceError prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryCatchComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryCatch (World V context scopes)
open TryFlowComposition (Implements)
variable {s t : World} {strict : Bool} {name : String} {v : V} {out : TryFlow.Result V}

open TryCatch (num flag before)

def inspect (strict : Bool) (n : Nat) : Statement :=
  (value strict "expObj").bind fun obj =>
    (property obj "foo").bind fun
      | .primitive (.number x) =>
        assign strict "catchAccessed" (flag (Harness.strict (.number x) (num n)))
      | _ => .blocked "expected a number field"

theorem inspect_eq (strict n s) : effect (inspect strict n) s = TryCatch.inspect strict n s := by
  rw [inspect,sequence,value_eq,TryCatch.inspect]
  cases TryCatch.fetch strict "expObj" s with
  | none => rfl
  | some obj =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [sequence,property_eq]
    cases TryCatch.property s obj "foo" with
    | none => rfl
    | some field =>
      cases field with
      | primitive d =>
        cases d with
        | number x => exact assign_eq strict "catchAccessed" _ s
        | _ => rfl
      | _ => rfl

def instanceOf (err : V) : Code World Bool :=
  match err with
  | .object i => AnnexConflictComposition.isReference i
  | _ => .blocked "expected an error object"

theorem instanceOf_eq (err s) : effect (instanceOf err) s =
    (TryCatch.referenceCheck s err).map fun b => (b,s) := by
  cases err with
  | object i => exact AnnexConflictComposition.reference_eq s i
  | _ => rfl

def second (strict : Bool) := catchAs "e" <|
  (value strict "e").bind fun err =>
    (instanceOf err).bind fun right => assign strict "catchAccessed" (flag right)

theorem second_eq (strict x) : Implements (second strict x) (TryCatch.second strict x) := by
  rw [second,TryCatch.second]
  apply catchAs_eq
  intro s
  dsimp only
  rw [sequence,value_eq]
  cases TryCatch.fetch strict "e" s with
  | none => rfl
  | some err =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [sequence,instanceOf_eq]
    cases TryCatch.referenceCheck s err with
    | none => rfl
    | some right => exact assign_eq strict "catchAccessed" (flag right) s

def Examined (strict : Bool) (x y : Nat) : Prop :=
  ∃ t u w, Trace (accept (attempt strict (.data (num x)))
      (catchAs "expObj" (inspect strict y))) (before x) () t ∧
    Trace (value strict "catchAccessed") t (flag true) t ∧
    Trace (write strict "catchAccessed" (flag false)) t () u ∧
    Trace (accept (read strict "expObj") (second strict)) u () w ∧
    Trace (value strict "catchAccessed") w (flag true) w

theorem examined_iff {x y} : Examined strict x y ↔ TryCatch.Examined strict x y := by
  apply exists_congr; intro a
  apply exists_congr; intro b
  apply exists_congr; intro c
  rw [accept_iff (attempt_eq _ _) (catchAs_eq (inspect_eq _ _) _),value_iff,write_iff,
    accept_iff (read_eq _ _) (second_eq _),value_iff]
  rfl

theorem expired {x y} (ok : Examined strict x y) :
    ∃ u, Trace (read strict "expObj") u (.thrown (.object 5)) u := by
  obtain ⟨a,u,_,ran,hit,reset,_⟩ := examined_iff.mp ok
  refine ⟨u,trace_iff.mpr ?_⟩
  rw [read_eq]
  apply TryCatch.expired (x := x) (y := y)
  rw [TryCatch.step,TryCatch.accept_iff.mpr ran]
  dsimp only [Option.bind,Bind.bind]
  rw [hit]; exact reset

end JsProof.Test262.TryCatchComposition

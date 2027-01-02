import FlowVariableFrameSlots
import FlowLexicalInitLookup

/-!
Push one local frame before each nested invocation, resolve the
first occupied cell, then pop exactly the entered frame. Writes
through an empty frame survive, writes to its own declaration do not.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.VariableFrameComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key)
open Values (Text)
open GeneratorMeta (V key ascii num flag truth)
open VariableFrame (x y z other stringValue conditional Choices Pair Round Chain Selection)
open FunctionResolutionComposition (fill fill_eq self self_eq accessing)
open EvalObject (put put_eq)
variable {p : VariableFrame.Program} {strict : Bool} {g t : Object} {v : V}

open LexicalInitComposition (resolve resolve_eq assign assign_eq)
open VariableFrame (mutable)
variable {e f : Chain}

def enter (declares : Bool) : Code Chain Unit :=
  Flow.Linear.modify fun e => (if declares then mutable .undef else none) :: e

def setCell (strict : Bool) (rhs : V) : Code Chain Unit :=
  .read fun e =>
    (assign strict rhs e).bind fun
    | (.changed,t) => .write t (.done ())
    | _ => .blocked "assignment did not change binding"

theorem set_eq (strict rhs e) : store (setCell strict rhs) e = VariableFrame.update strict rhs e := by
  rw [setCell,store_read,store_bind,assign_eq,VariableFrame.update]
  rcases AsyncNamedScope.assign strict rhs e with _|⟨why,t⟩
  · rfl
  · cases why <;> rfl

def leave : Code Chain Unit := .read fun
  | _::tail => .write tail (.done ())
  | [] => .blocked "missing frame"

def nested (strict declares : Bool) (v : V) : Code Chain Unit :=
  (enter declares).bind fun _ => (setCell strict v).bind fun _ => leave

theorem entered (d e) : store (enter d) e = some (VariableFrame.enter d e) := rfl

theorem nested_eq (strict declares v e) :
    store (nested strict declares v) e = VariableFrame.nested strict declares v e := by
  rw [nested,store_prefix (entered ..),VariableFrame.nested]
  apply store_after (set_eq ..)
  intro t; cases t <;> rfl

def get : Code Chain V :=
  .read fun e => (resolve e).bind fun v => fetch v .done

theorem get_eq (e) : effect get e = (AsyncNamedScope.get e).map (fun v => (v,e)) := by
  rw [get,effect,sequence,resolve_eq]
  cases AsyncNamedScope.get e <;> rfl

def level (strict declares : Bool) (first shared hidden : V) : Code Chain V :=
  (enter declares).bind fun _ => (setCell strict first).bind fun _ =>
    (nested strict false shared).bind fun _ =>
      (nested strict true hidden).bind fun _ =>
        get.bind fun seen => leave.bind fun _ => .done seen

theorem level_eq (strict d a b c e) :
    effect (level strict d a b c) e = VariableFrame.level strict d a b c e := by
  rw [level,resume,entered,VariableFrame.level]
  dsimp only [Bind.bind,Option.bind]
  rw [resume,set_eq]; apply continue_eq; intro t
  rw [resume,nested_eq]; apply continue_eq; intro u
  rw [resume,nested_eq]; apply continue_eq; intro w
  rw [accessing (get_eq ..)]; apply continue_eq; intro _
  cases w <;> rfl

theorem local_returns (strict a b c e) : Trace (level strict true a b c) e b e :=
  trace_iff.mpr ((level_eq ..).trans (VariableFrame.local_level ..))

theorem shared_returns (strict a b c initial tail) :
    Trace (level strict false a b c) (mutable initial::tail) b (mutable b::tail) :=
  trace_iff.mpr ((level_eq ..).trans (VariableFrame.captured_level ..))

end JsProof.Test262.VariableFrameComposition

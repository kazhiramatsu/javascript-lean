import JModelIteratorDenseArguments
import JModelIteratorInputsObserve
import JModelIteratorDenseMethods
import Test262IteratorLimits

/-!
One shared iterator and an optional conversion object are installed before any trial. Preserve the function and receiver identities of the conversion hook.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorBudget
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorPlan (Apply)
open Test262.IteratorLimits (Site Trial home)
open IteratorInputs (Atom)
open IteratorApply (dispatch dispatch_iff)
variable {a : Apply} {ms : List Apply} {p : Test262.IteratorLimits.Program}
  {site : Option Site} {s u z : IteratorApply.Env} {v : V} {q : Trial} {qs : List Trial}
open Test262.IteratorLimits (Argument Want)
open FromClient (allocate)

def install : Code Memory Site :=
  (allocate IteratorShape.ordinaryFunction).bind fun fn =>
    (allocate {prototype := some root,properties :=
      [(.symbol Symbols.Constant.toPrimitive.id,.fresh (.object fn))]}).bind fun id =>
        .done ⟨fn,id⟩

def prepare (flag : Bool) : Code Memory (Option Site) :=
  if flag then install.bind fun x => .done (some x)
  else .done none

theorem prepare_iff {flag : Bool} :
    Ends (prepare flag) h site t ↔ Test262.IteratorLimits.prepare h flag = (site,t) := by
  rw [relation,Flow.Linear.runs_iff]
  cases flag <;> exact Option.some.injEq _ _ |>.to_iff

def evaluate (site : Option Site) : Argument → Code IteratorApply.Env V
  | .literal x => .done (.primitive x.value)
  | .bigZero => .done (.primitive (.big 0))
  | .symbol name => IteratorDense.value (.symbol name)
  | .hook => fetch site fun x => .done (.object x.owner)

theorem evaluate_iff {x : Argument} :
    Ends (evaluate site x) s v u ↔ Test262.IteratorLimits.evaluate site s x = some (v,u) := by
  cases x with
  | symbol name =>
    rw [evaluate,IteratorDense.value_iff]
    exact ⟨fun hit => by cases hit; rfl,fun hit => by cases hit; rfl⟩
  | _ => cases site <;> rw [relation,Flow.Linear.runs_iff] <;> rfl

theorem expected_iff {goal : Want} :
    Test262.IteratorLimits.expect s goal (result,t) = true ↔
      Test262.IteratorLimits.Expected s goal (result,t) := by
  cases goal with
  | typeError | normal => exact IteratorInputVM.result_iff
  | rangeError =>
    cases result with
    | throwValue x =>
      cases x with
      | object id =>
        rw [Test262.IteratorLimits.expect,Test262.IteratorLimits.Expected,
          decide_eq_true_iff,IteratorConsumerVM.static_object]
      | _ => exact ⟨fun hit => (by cases hit),False.elim⟩
    | _ => exact ⟨fun hit => (by cases hit),False.elim⟩

end JsProof.JSCert.Registered.IteratorBudget

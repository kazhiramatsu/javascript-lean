import FlowEvalInterval
import FlowAnnexEvalCells
import Test262AsyncEvalDefaultSlots

/-!
Reserve all parameter names, optionally install the unmapped arguments
object and initialize exactly the names preceding the default expression.
The fresh lexical frame and the parameter frame lie inside the sloppy
eval search interval. No argument slot is initialized by that search.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AsyncEvalDefaultComposition
open Flow.Linear
open AsyncEvalParams (Frame reserve assignSlot makeArguments)
open AsyncEvalDefault (Callable Declaration fillSlots place)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {f : Callable} {d : Declaration}


def reserveAll : List String → Code Frame Unit
  | [] => .done ()
  | x :: xs => (modify fun (slots : Frame) => slots ++ [(x,AsyncEvalParams.Slot.uninitialized)]).bind fun _ =>
      reserveAll xs

theorem reserve_eq (xs : List String) (slots : Frame) :
    store (reserveAll xs) slots = some (slots ++ reserve xs) := by
  induction xs generalizing slots with
  | nil => exact congrArg some (List.append_nil slots).symm
  | cons x xs ih =>
    rw [reserveAll,store_prefix (modify_eq _ _),ih,List.append_assoc]
    rfl

def arguments (f : Callable) : Code Frame Unit :=
  if f.form = .arrow then .done ()
  else if makeArguments true f.names .empty then
    modify fun slots => ("arguments",.unmappedArguments) :: slots
  else .done ()

theorem arguments_eq (f : Callable) :
    store (arguments f) (reserve f.names) = some f.initial := by
  unfold arguments Callable.initial
  by_cases isArrow : f.form = .arrow
  · rw [ite_eq_left isArrow,ite_eq_left isArrow]; rfl
  · rw [ite_eq_right isArrow,ite_eq_right isArrow]
    unfold AsyncEvalParams.install
    cases makeArguments true f.names .empty <;> rfl

def assignEarlier : List String → Code Frame Unit
  | [] => .done ()
  | name :: more => (modify (assignSlot name)).bind fun _ => assignEarlier more

theorem initialize_eq (xs : List String) (slots : Frame) :
    store (assignEarlier xs) slots = some (fillSlots xs slots) := by
  induction xs generalizing slots with
  | nil => rfl
  | cons x xs ih =>
    rw [assignEarlier,store_prefix (modify_eq _ _),ih,fillSlots]

theorem initialize_append (xs ys : List String) (s t : Frame) :
    Trace (assignEarlier (xs ++ ys)) s () t ↔
      ∃ u, Trace (assignEarlier xs) s () u ∧ Trace (assignEarlier ys) u () t := by
  have eq : assignEarlier (xs ++ ys) = (assignEarlier xs).bind fun _ => assignEarlier ys := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.cons_append,assignEarlier,assignEarlier,ih]
      rfl
  rw [eq,then_iff]

def prepare (f : Callable) : Code Frame Unit :=
  (reserveAll f.names).bind fun _ => (arguments f).bind fun _ => assignEarlier f.before

theorem prepare_eq (f : Callable) : store (prepare f) [] = some f.frame := by
  have initial : store (reserveAll f.names) [] = some (reserve f.names) := reserve_eq _ []
  rw [prepare,store_prefix initial,store_prefix (arguments_eq f),initialize_eq]; rfl

def gate (name : String) : Code Frame ScopeEval.Place :=
  .read fun slots => EvalInterval.route false [[],slots.map Prod.fst] name

theorem gate_eq (f : Callable) (name : String) :
    effect (gate name) f.frame = some (place f name,f.frame) := by
  rw [gate,effect,EvalInterval.route_eq]; rfl

theorem interval {name : String} {q : ScopeEval.Place} {slots : Frame} :
    Trace ((prepare f).bind fun _ => gate name) [] q slots ↔
      ScopeEval.Instantiated false f.interval name q ∧ f.frame = slots := by
  rw [then_iff]
  constructor
  · rintro ⟨mid,init,check⟩
    rw [Trace,store_trace,prepare_eq,Option.some.injEq] at init
    subst mid
    rw [Trace,trace_iff,gate,effect,← trace_iff] at check
    exact EvalInterval.exact_place.mp check
  · intro h
    refine ⟨_,store_trace.mpr (prepare_eq f),?_⟩
    rw [Trace,trace_iff,gate,effect,← trace_iff]
    exact EvalInterval.exact_place.mpr h

end JsProof.Test262.AsyncEvalDefaultComposition

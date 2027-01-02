import JModelModuleLogic
import FlowLinearJobs
import Test262ModuleOrder

/-!
Allocate each exported capability once and register the signal, catch,
release and report observers in program order. Entering the leaf occurs
before either aggregate subscribes. Both editions use this same plan.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.OrderStart

attribute [local congr] ModuleLogic.transition
open Test262 Test262.ModuleOrder
open Flow.Linear (Code effect)
abbrev Transition := World → Option World

def applyOne (f : Transition) : Code World Unit :=
  .action (fun s => (f s).map (Prod.mk ())) "invalid module order transition"

def series : List Transition → Code World Unit
  | [] => .done ()
  | x::xs => (applyOne x).bind fun _ => series xs

theorem series_eq (xs : List Transition) (s : World) :
    effect (series xs) s = (xs.foldlM (fun w (f : Transition) => f w) s).map (Prod.mk ()) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [series,Flow.Linear.sequence,List.foldlM_cons,applyOne,Flow.Linear.action]
    cases x s with
    | none => rfl
    | some t => exact ih t

def resolvers (p : Setup) : Code World Unit :=
  series (p.keys.map fun x w => alloc w (.cell ⟨p.provider,x⟩))

theorem resolvers_eq (p : Setup) : effect (resolvers p) {} =
    (withResolvers p).map (Prod.mk ()) := by
  rw [resolvers,series_eq,withResolvers]
  apply congrArg (Option.map (Prod.mk ()))
  generalize p.keys = keys
  generalize ({} : World) = s
  induction keys generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.foldlM_cons,List.foldlM_cons]
    exact ModuleLogic.transition rfl ih

def subscriptions (p : Setup) : Code World Unit :=
  series [
    fun w => thenDo w (.cell p.leafReady) .outer .startParent,
    fun w => thenDo w .outer (.caught .parent) (.recover .parent),
    fun w => enter p w .leaf,
    fun w => thenDo w (.finalized .leaf) (.caught .leaf) (.recover .leaf),
    fun w => alloc w .imports,
    fun w => listen w (.caught .parent) (.eachImport .parent),
    fun w => listen w (.caught .leaf) (.eachImport .leaf),
    fun w => alloc w .starts,
    fun w => listen w (.cell p.first) (.eachStart 0),
    fun w => listen w (.cell p.second) (.eachStart 1),
    fun w => thenDo w .starts .release .release,
    fun w => thenDo w .imports .report .report]

def start (p : Setup) : Code World Unit :=
  (resolvers p).bind fun _ => subscriptions p

theorem start_eq (p : Setup) : effect (start p) {} = (launch p).map (Prod.mk ()) := by
  rw [start,Flow.Linear.sequence,resolvers_eq,launch]
  cases withResolvers p with
  | none => rfl
  | some w =>
    change effect (subscriptions p) w = _
    rw [subscriptions,series_eq]
    simp only [List.foldlM_cons,List.foldlM_nil,ModuleLogic.finish]
    rfl

theorem start_iff {p : Setup} {w : World} :
    effect (start p) {} = some ((),w) ↔ launch p = some w := by
  rw [start_eq]
  cases launch p <;> simp

end JsProof.JSCert.Registered.OrderStart

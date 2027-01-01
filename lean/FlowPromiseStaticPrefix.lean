import FlowPromiseTryProbe
import Test262PromiseStaticAbort

/-!
Allocate the argument array before invoking a static operation on an
invalid receiver. Both the optional typeof preface and each thrown
exception are tested separately. Preserve false verdicts too.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseStaticComposition
open PromiseStatic
open PromiseTry (State)
open PromiseTryComposition (Code checks)
open Flow.Linear (effect machine expansion fetch insist store)
open Flow.Linear.Trials (run)

def trial (p : Trial) : Code Bool :=
  .read fun _ =>
    if p.array then PromiseTryComposition.reserve.bind fun _ => PromiseTryComposition.probe p.probe
    else PromiseTryComposition.probe p.probe

theorem trial_eq (p : Trial) (s : State) : effect (trial p) s = some (p.run s) := by
  rw [trial,effect,Trial.run,Trial.before]
  cases p.array with
  | false => exact PromiseTryComposition.probe_eq p.probe s
  | true =>
    rw [ite_eq_left rfl,Flow.Linear.resume]
    exact PromiseTryComposition.probe_eq p.probe s.reserve

theorem trials_eq (ps : List Trial) (s : State) :
    effect (run trial ps) s = some (trials s ps) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [run,Flow.Linear.sequence,trial_eq,trials]
    cases p.run s with
    | mk ok t =>
      cases ok with
      | true => exact ih t
      | false => rfl

def preface (h : Option Header) (ps : List Trial) : Code Bool :=
  (checks (prior h)).bind fun ok => if ok then run trial ps else .done false

theorem preface_eq (h : Option Header) (ps : List Trial) (s : State) :
    effect (preface h ps) s = some (attempt s h ps) := by
  rw [preface,Flow.Linear.sequence,PromiseTryComposition.checks_eq,attempt]
  cases PromiseTry.verify s (prior h) with
  | mk ok t =>
    cases ok with
    | false => rfl
    | true => exact trials_eq ps t

theorem preface_iff {h : Option Header} {ps : List Trial} {s t : State} :
    Flow.VM.Trace expansion (Flow.VM.start (preface h ps) s)
      (Flow.VM.start (.done true) t) ↔ Attempted s h ps t := by
  rw [Flow.Linear.trace_iff,preface_eq,Option.some.injEq,attempt_iff]

end JsProof.Test262.PromiseStaticComposition

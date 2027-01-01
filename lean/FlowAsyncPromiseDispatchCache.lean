import FlowAsyncPromiseDispatchVisit
import FlowLinearIsolate
import Test262AsyncPromiseDispatchLedger

/-!
Capture both bound functions before writing either override. The method
table is local to acquisition. Only the cached descriptor is visible to
the loop, even when the input list is empty.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseDispatchComposition
open AsyncPromiseDispatch
open AsyncPromiseIter (Ledger Work Batch)
open AsyncLedger (Step)
open Async (Outcome)
open Flow.Linear (Code effect store machine expansion fetch insist)

def installBase (d : Descriptor) : Code Methods Unit :=
  .read fun m => .write {m with base := d} (.done ())

def hooks (setup : Setup) : Code Methods Unit :=
  .read fun start => fetch (start.capture .native) fun base =>
    match setup with
    | .numbered sub _ =>
      let next := installBase {action := .counted base}
      if sub then
        fetch (start.capture .custom) fun custom =>
          .write {start with subclass := some {action := .counted custom}} next
      else next
    | .getter _ => installBase ⟨.counted base,true⟩
    | .resolveProbe _ n => installBase {action := .inspect base n}
    | .thenProbe .. | .forEach .. => .done ()

theorem hooks_eq (setup : Setup) :
    store (hooks setup) {} = install setup := by
  cases setup with
  | numbered sub => cases sub <;> rfl
  | _ => rfl

theorem distinct (ns : List Nat) :
    ∃ m b d, ({} : Methods).capture .native = some b ∧
      ({} : Methods).capture .custom = some d ∧
      Flow.Runs machine (hooks (.numbered true ns)) {} () m ∧
      (m.read .native).action = .counted b ∧ (m.read .custom).action = .counted d ∧
      b.target = d.target ∧ b.receiver = .native ∧ d.receiver = .custom ∧ b ≠ d := by
  obtain ⟨m,b,d,x,y,set,obs⟩ := captured_before_write ns
  exact ⟨m,b,d,x,y,Flow.Linear.store_iff.mpr ((hooks_eq _).trans set),obs⟩

def lookup (setup : Setup) (target : Target) : Step Cached :=
  insist (canSelect setup target.owner) <|
    (Flow.Linear.isolate {} (hooks setup)).bind fun p =>
      .read fun _ => .done ⟨target.owner,p.2.read target.owner⟩

theorem lookup_eq (setup : Setup) (target : Target) (w : Ledger) :
    effect (lookup setup target) w = (cache setup target).map (fun c => (c,w)) := by
  rw [lookup,cache]
  cases canSelect setup target.owner with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl,Flow.Linear.sequence,Flow.Linear.isolate_eq,
      Flow.Linear.store_effect,hooks_eq]
    cases install setup <;> rfl

def call (op : AsyncPromiseIter.Op) (setup : Setup) (target : Target)
    (args : List Argument) : Step Call :=
  (lookup setup target).bind fun selected => .read fun w =>
    let ctx := Context.mk op setup args selected
    (walkPlan ctx (ctx.begin w) args).bind fun result => .done ⟨ctx,result⟩

def outcome (call : Call) : Call × Ledger := (call,call.cursor.ledger)

def invoke (op : AsyncPromiseIter.Op) (setup : Setup) (target : Target)
    (args : List Argument) (w : Ledger) : Option Call := do
  let selected ← cache setup target
  let ctx := Context.mk op setup args selected
  return ⟨ctx,← walk ctx (ctx.begin w) args⟩

theorem call_eq (op : AsyncPromiseIter.Op) (setup : Setup) (target : Target)
    (args : List Argument) (w : Ledger) :
    effect (call op setup target args) w = (invoke op setup target args w).map outcome := by
  rw [call,Flow.Linear.sequence,lookup_eq,invoke]
  cases cache setup target with
  | none => rfl
  | some selected =>
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
    let ctx := Context.mk op setup args selected
    rw [effect,Flow.Linear.sequence]
    have h := walk_eq ctx (ctx.begin w) args
    change effect (walkPlan ctx (ctx.begin w) args) w = _ at h
    rw [h]
    cases walk ctx (ctx.begin w) args with
    | none => rfl
    | some r => cases r <;> rfl

end JsProof.Test262.AsyncPromiseDispatchComposition

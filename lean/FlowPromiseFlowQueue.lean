import FlowPromiseFlowCache
import Test262PromiseFlowQueue

/-!
An ignored combinator has no observer or host listener. Only element
jobs run. The witness contains the actual ledger before and after the
FIFO drain together with the synchronous getter and call counts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseFlowComposition
open PromiseFlow
open AsyncPromiseIter (Ledger)
open Flow.Linear (Code effect machine expansion store fetch insist isolate)

open AsyncPromiseDispatch (Argument Context Cursor Call)
open AsyncPromiseDispatchComposition (queue queue_eq settleCall settle_eq)
open AsyncLedger (Step)

def prepare (op : Comb) (xs : List Seed) : Step (List Argument × Cursor) :=
  AsyncLedger.alloc.bind fun _ =>
    (Flow.Events.compile value xs).bind fun args =>
      (enroll op true args).bind fun p =>
        (settleCall ⟨p.1,.ok p.2⟩).bind fun _ => .done (args,p.2)

def ready (op : Comb) (xs : List Seed) : Option ((List Argument × Cursor) × Ledger) := do
  let (s,args) ← allocateAll reserve xs
  let (ctx,c) ← register op true s args
  let w ← (Call.mk ctx (.ok c)).settle
  return ((args,c),w)

theorem prepare_eq (op : Comb) (xs : List Seed) :
    effect (prepare op xs) {} = ready op xs := by
  rw [prepare,Flow.Linear.resume,AsyncLedger.alloc_eq,ready]
  change effect _ reserve = _
  rw [Flow.Linear.sequence,seeds.effects]
  cases allocateAll reserve xs with
  | none => rfl
  | some p =>
    obtain ⟨s,args⟩ := p
    dsimp only [Option.bind_eq_bind,Option.bind,Option.map,Prod.swap]
    rw [Flow.Linear.sequence,enroll_eq]
    cases register op true s args with
    | none => rfl
    | some p =>
      obtain ⟨ctx,c⟩ := p
      dsimp only [Option.bind_eq_bind,Option.bind,Option.map,enrolled]
      rw [Flow.Linear.resume]
      have h := settle_eq ⟨ctx,.ok c⟩
      change store _ c.ledger = _ at h
      rw [h]
      cases (Call.mk ctx (.ok c)).settle <;> rfl

def getter (op : Comb) (xs : List Seed) : TrialCode Report :=
  (isolate {} (prepare op xs)).bind fun p =>
    let args := p.1.1
    let c := p.1.2
    let ledger := p.2
    (isolate [] (notes (startTrace true ++ visits false 0 args))).bind fun effects =>
      (isolate (beginDrain ledger) (queue (runner op) c.counts (phases c.index))).bind fun result =>
        .done {
          trace := effects.2, native := true, world := result.2.batch.ledger,
          jobs := ledger.queue, seen := result.2.seen}

theorem getter_eq (op : Comb) (xs : List Seed) :
    effect (getter op xs) () = (getterRun op xs).map (fun r => (r,())) := by
  rw [getter,Flow.Linear.sequence,Flow.Linear.isolate_eq,prepare_eq,ready,getterRun]
  cases allocateAll reserve xs with
  | none => rfl
  | some p =>
    obtain ⟨s,args⟩ := p
    dsimp only [Option.bind_eq_bind,Option.bind]
    cases register op true s args with
    | none => rfl
    | some p =>
      obtain ⟨ctx,c⟩ := p
      dsimp only [Option.bind_eq_bind,Option.bind]
      cases (Call.mk ctx (.ok c)).settle with
      | none => rfl
      | some w =>
        dsimp only [Option.bind_eq_bind,Option.bind,Option.map,Option.pure_def]
        rw [Flow.Linear.sequence,Flow.Linear.isolate_eq,Flow.Linear.store_effect,notes_eq]
        dsimp only [Option.bind_eq_bind,Option.bind,Option.map]
        rw [Flow.Linear.sequence,Flow.Linear.isolate_eq,Flow.Linear.store_effect,queue_eq]
        cases AsyncPromiseDispatch.drain (runner op) c.counts (beginDrain w) (phases c.index) <;> rfl

theorem getter_iff {op : Comb} {xs : List Seed} {r : Report} :
    Flow.Runs machine (getter op xs) () r () ↔ Queued op xs r := by
  rw [Flow.Linear.runs_iff,getter_eq,← PromiseFlow.getter_iff]
  cases getterRun op xs <;> constructor <;> intro h <;> cases h <;> rfl

end JsProof.Test262.PromiseFlowComposition

import Test262AsyncAtomicPollPlan

/-!
Every pre-assignment endpoint retains the empty application binding. The execution summary includes both phases of the last job, all settled promises, written slots, waiter state and order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicPoll
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper requests addAll)
open AsyncAtomicExpiry (expired)
open AtomicWaitGate (Layout)
open AsyncAtomicImmediate (Work Ledger Job unitResult arrayResult)
open Async (Outcome)

/-- Retain every prefix endpoint before the assignment job. -/
inductive Before (k : Kind) : State → List Task → State → Prop where
  | nil : s.reply = none → Before k s [] s
  | cons : s.reply = none → step k s a = some t → Before k t xs u → Before k s (a::xs) u

def prior (k : Kind) : State → List Task → Option State
  | s,xs => do
    guard s.reply.isNone
    match xs with
    | [] => pure s
    | a::as => prior k (← step k s a) as

theorem prior_iff : prior k s xs = some u ↔ Before k s xs u := by
  constructor
  · intro ok
    induction xs generalizing s with
    | nil =>
      rw [prior] at ok
      obtain ⟨_,clear,ok⟩ := unpack ok
      cases ok
      exact .nil (Option.isNone_iff_eq_none.mp (GeneratorMeta.guarded clear))
    | cons a xs ih =>
      rw [prior] at ok
      obtain ⟨_,clear,ok⟩ := unpack ok
      obtain ⟨_,one,rest⟩ := unpack ok
      exact .cons (Option.isNone_iff_eq_none.mp (GeneratorMeta.guarded clear)) one (ih rest)
  · intro path
    induction path with
    | nil empty => rw [prior,empty]; rfl
    | cons empty first _ ih =>
      rw [prior,empty]
      exact repack (x := ()) rfl (repack first ih)

theorem Before.steps (run : Before k s xs u) : Steps k s xs u := by
  induction run with
  | nil => exact .nil
  | cons _ first _ ih => exact .cons first ih

theorem Before.waiting (run : Before k s (xs ++ ys) u) (path : Steps k s xs t) :
    t.reply = none := by
  induction path with
  | nil => cases run <;> assumption
  | cons x _ ih =>
    cases run with
    | cons _ y rest =>
      cases Option.some.inj (x.symm.trans y)
      exact ih rest

def Kind.answer : Kind → Outcome
  | .single => value expired
  | .group _ => arrayResult

def Kind.results (k : Kind) := List.replicate k.inputs.length expired

structure Summary where
  waiting : List Waiter
  log : List Effect
  order : List Nat
  slots : List (Option Text)
  count : Nat
  due : List Job
  queue : List Job
  unhandled : List Nat
  aggregate : Option (Async.Promise Work)
  callback : Option (Async.Promise Work)
  inputs : List (Option (Async.Promise Work))
  ignored : List (Option (Async.Promise Work))
  reported : Option (List Text)

def record (k : Kind) (ready out : State) : Summary :=
  let ids := match k with | .single => [] | .group _ => [2,4,6]
  ⟨out.archive.waiting 0,out.archive.events,out.order,out.cells,out.remaining,
   ready.tasks.queue,out.tasks.queue,out.tasks.unhandled,out.tasks.lookup 0,
   out.tasks.lookup 1,ids.map out.tasks.lookup,ids.map (fun i => out.tasks.lookup (i+1)),out.reply⟩

def summary (k : Kind) (p : Order) : Summary :=
  let written := match k with | .single => [] | .group _ => p.slots
  ⟨[],(tickets k p).map AsyncAtomicExpiry.signal,written,
   List.replicate written.length (some expired),0,[(.examine,k.answer)],[],[],
   some (.settled k.answer),some (.settled k.answer),
   List.replicate written.length (some (.settled (value expired))),
   List.replicate written.length (some (.settled unitResult)),some k.results⟩

def execute (k : Kind) (xs : List Task) : Option Summary := do
  let s ← prepare k
  let t ← prior k s xs
  let u ← t.react k
  pure (record k t u)

end JsProof.Test262.AsyncAtomicPoll

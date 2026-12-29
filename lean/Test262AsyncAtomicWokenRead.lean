import Test262AsyncAtomicWokenLex

/-!
Decode the exact parent and expanded child stages. Check both occurrences of a repeated lexical assertion and the single awaited expression form.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicWoken
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicAgent (View)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper notifiedText)
open AsyncAtomicAgent (Ledger message unit)
open Async (Outcome)
open AtomicWaitGate (Layout)
open AsyncAtomicExpiry (expired)

open AsyncAtomicWake (Sample Clock Measured)
open AsyncAtomicRace (Place accepted schedule project sent pending clear)
open AsyncAtomicExpiry (fire signal expires)
open AsyncAtomicNotify (WaitState add)

open AsyncFromSync (take tight textToken)
open AtomicAgent (host)

def startup : Read View := fun ts => do
  let (true,t) ← AtomicWaitGate.announce ts | none
  let t ← take [.word "const",.word "RUNNING",.eq,.number 1,.semi] t
  let t ← take [.word "const",.word "TIMEOUT",.eq,.word "$262",.dot,.word "agent",.dot,
    .word "timeouts",.dot,.word "huge",.semi] t
  let (v,t) ← AtomicAgent.makeView t
  guard (v ≠ .short)
  pure (v,← host "start" t)

def inspect (v : View) (t : Tokens) : Option Tokens := do
  let t ← take [.word "async"] (← host "receiveBroadcast" t)
  let t ← take [.lp,.word "sab",.rp] (← tight t)
  let t ← take [.arrow,.lc] (← tight t)
  let t ← take [.word "const",.word v.name,.eq,.word "new",.word v.ctor,.lp,
    .word "sab",.rp,.semi] t
  let t ← take [.word "Atomics",.dot,.word "add",.lp,.word v.name,.comma,.number 1,
    .comma,v.literal 1,.rp,.semi] t
  let t ← host "monotonicNow" (← take [.word "const",.word "before",.eq] t)
  let t ← take [.rp,.semi,.word "const",.word "unpark",.eq,.word "await",
    .word "Atomics",.dot,.word "waitAsync",.lp,.word v.name,.comma,.number 0,
    .comma,v.literal 0,.comma,.number 10000,.rp,.dot,.word "value",.semi] t
  let t ← host "monotonicNow" (← take [.word "const",.word "duration",.eq] t)
  let t ← take [.rp,.minus,.word "before",.semi] t
  let t ← take [.word "duration",.rp,.semi] (← host "report" t)
  let t ← take [.word "unpark",.rp,.semi] (← host "report" t)
  take [.rp,.semi,.rc,.rp,.semi] (← host "leaving" t)

def verify (v : View) (text : Text) : Option Unit := do
  let ts ← AtomicAgent.scanWorker text
  let [] ← inspect v ts | none
  pure ()

def notice (v : View) : Read Nat := fun ts => do
  let (some ⟨.omitted,n⟩,t) ← AtomicAgent.notice v ts | none
  pure (n,t)

def compareResult : Read Text := fun ts => do
  let (expected,t) ← textToken (← take [.word "result",.comma] (← AtomicImmediate.same ts))
  let (_,t) ← textToken (← take [.comma] t)
  pure (expected,← take [.rp,.semi] t)

def receive (v : View) : Read (List Text) := fun ts => do
  let binding := if v.layout.big then "const" else "let"
  let t ← host "getReportAsync" (← take [.word binding,.word "lapse",.eq,.word "await"] ts)
  let t ← take [.rp,.semi,.word "assert",.lp,.word "lapse",.word "<",.word "TIMEOUT",.comma] t
  let (_,t) ← textToken t
  let t ← take [.rp,.semi] t
  if v.layout.big then
    let t ← host "getReportAsync" (← take [.word "const",.word "result",.eq,.word "await"] t)
    let (first,t) ← compareResult (← take [.rp,.semi] t)
    let (second,t) ← compareResult t
    pure ([first,second],t)
  else
    let t ← host "getReportAsync" (← take [.word "await"] (← AtomicImmediate.same t))
    let (expected,t) ← textToken (← take [.rp,.comma] t)
    let (_,t) ← textToken (← take [.comma] t)
    pure ([expected],← take [.rp,.semi] t)

def continuation (v : View) : Read Program := fun ts => do
  let (first,t) ← notice v (← AsyncAtomicAgent.parent v ts)
  let (claims,t) ← receive v t
  let (last,t) ← notice v t
  let t ← take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] t
  pure (⟨v,first,claims,last⟩,t)

theorem linked (ok : continuation v ts = some (p,t)) : p.view = v := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  cases ok; rfl

def readProgram : Read Program := fun ts => do
  let (v,ts) ← startup ts
  let (text,ts) ← expand (ts.length+1) true ts
  let ts ← take [.rp,.semi] ts
  let _ ← verify v text
  continuation v ts

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

def Spawned (tokens : Tokens) (p : Program) (text : Text) :=
  ∃ a b c ts, startup tokens = some (p.view,a) ∧ Expanded true a text b ∧
    take [.rp,.semi] b = some c ∧
    (∀ u ∈ text, u < 128) ∧
    Numeral.Scanner.Stream.Scanned AtomicAgent.part false (text.map Char.ofNat) ts ∧
    inspect p.view ts = some [] ∧ continuation p.view c = some (p,[])

theorem generated (ok : parse tokens = some p) : ∃ text, Spawned tokens p text := by
  obtain ⟨⟨v,a⟩,start,more⟩ := unpack (consumed ok)
  obtain ⟨⟨text,b⟩,build,more⟩ := unpack more
  obtain ⟨c,next,more⟩ := unpack more
  obtain ⟨_,inner,done⟩ := unpack more
  obtain ⟨ts,scan,inner⟩ := unpack inner
  obtain ⟨tail,read,inner⟩ := unpack inner
  cases tail with
  | cons => cases inner
  | nil =>
    have same := linked done
    subst v
    obtain ⟨safe,workerTokens⟩ := AtomicAgent.worker_scanned scan
    exact ⟨text,a,b,c,ts,start,expanded build,next,safe,workerTokens,read,done⟩

end JsProof.Test262.AsyncAtomicWoken

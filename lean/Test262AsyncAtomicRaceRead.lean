import Test262AsyncAtomicRaceService
import Test262AsyncAtomicAgentRead

/-!
Consume the closed parent and the expanded receiveBroadcast callback. The sole permitted template reference is RUNNING. The worker must announce before the infinite wait. The caller tests the exact notify count before requesting the report.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicRace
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
open AsyncAtomicAgent (Ledger message unit Reading Started)
open Async (Outcome)

open AsyncFromSync (take tight)
open AtomicAgent (host expand)
def lex := AtomicAgent.lex

def startup (ts : Tokens) : Option Tokens := do
  let (true,t) ← AtomicWaitGate.announce ts | none
  host "start" (← take [.word "const",.word "RUNNING",.eq,.number 1,.semi] t)

def worker (v : View) (t : Tokens) : Option Tokens := do
  let t ← take [.word "async"] (← host "receiveBroadcast" t)
  let t ← take [.lp,.word "sab",.rp] (← tight t)
  let t ← take [.arrow,.lc] (← tight t)
  let t ← take [.word "const",.word v.name,.eq,.word "new",.word v.ctor,.lp,
    .word "sab",.rp,.semi] t
  let t ← take [.word "Atomics",.dot,.word "add",.lp,.word v.name,.comma,.number 1,
    .comma,v.literal 1,.rp,.semi] t
  let t ← take [.word "await",.word "Atomics",.dot,.word "waitAsync",.lp,.word v.name,
    .comma,.number 0,.comma,v.literal 0,.comma,.word "NaN",.rp,.dot,.word "value",.rp,.semi]
    (← host "report" t)
  take [.rp,.semi,.rc,.rp,.semi] (← host "leaving" t)

def verify (v : View) (text : Text) : Option Unit := do
  let ts ← AtomicAgent.scanWorker text
  let [] ← worker v ts | none
  pure ()

def continuation (v : View) : Read Program := fun ts => do
  let t ← AsyncAtomicAgent.parent v ts
  let (some ⟨.omitted,n⟩,t) ← AtomicAgent.notice v t | none
  let (x,t) ← AsyncAtomicAgent.assertion .plain t
  let t ← take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] t
  pure (⟨v,n,x⟩,t)

theorem linked (ok : continuation v ts = some (p,t)) : p.view = v := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨a,_⟩,_,ok⟩ := unpack ok
  cases a with
  | none => cases ok
  | some a =>
    obtain ⟨limit,n⟩ := a
    cases limit with
    | one => cases ok
    | omitted =>
      obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
      obtain ⟨_,_,ok⟩ := unpack ok
      cases ok
      rfl

def readProgram : Read Program := fun ts => do
  let ts ← startup ts
  let (text,ts) ← expand .plain (ts.length+1) true ts
  let (v,ts) ← AtomicAgent.afterStart none ts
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
  ∃ a b c ts, startup tokens = some a ∧ AtomicAgent.Expanded .plain true a text b ∧
    AtomicAgent.afterStart none b = some (p.view,c) ∧
    (∀ u ∈ text, u < 128) ∧
    Numeral.Scanner.Stream.Scanned AtomicAgent.part false (text.map Char.ofNat) ts ∧
    worker p.view ts = some [] ∧ continuation p.view c = some (p,[])

theorem generated (ok : parse tokens = some p) : ∃ text, Spawned tokens p text := by
  obtain ⟨a,start,more⟩ := unpack (consumed ok)
  obtain ⟨⟨text,b⟩,build,more⟩ := unpack more
  obtain ⟨⟨v,c⟩,next,more⟩ := unpack more
  obtain ⟨_,inner,done⟩ := unpack more
  obtain ⟨ts,scan,inner⟩ := unpack inner
  obtain ⟨tail,read,inner⟩ := unpack inner
  cases tail with
  | cons => cases inner
  | nil =>
    have same := linked done
    subst v
    obtain ⟨safe,workerTokens⟩ := AtomicAgent.worker_scanned scan
    exact ⟨text,a,b,c,ts,start,AtomicAgent.expanded build,next,safe,workerTokens,read,done⟩

end JsProof.Test262.AsyncAtomicRace

import Test262AsyncAtomicLocationObserve
import Test262AsyncAtomicLocationWorker

/-!
Require the exact host declarations, wait positions, constructor and counter argument, all four notifications in source order and both awaited report comparisons. The reader retains the actual assertion constants.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicLocation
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
open AsyncAtomicRace (Clock Serviced Polling Repeated First clear pending sent failed Caught)
open AsyncAtomicPair (Agent expected second counters)
open AtomicWaitGate (Layout)

open AsyncFromSync (take tight textToken)
open AtomicAgent (host)
open AsyncAtomicPair (annotation again)

def lex := AtomicAgent.lex

def startup (ts : Tokens) : Option Tokens := do
  let (true,t) ← AtomicWaitGate.announce ts | none
  let t ← take [.word "const",.word "NUMAGENT",.eq,.number 2,.semi] t
  host "start" (← take [.word "const",.word "RUNNING",.eq,.number 4,.semi] t)

def create (v : View) : Read View := fun t => do
  let t ← take [.rp,.semi,.word "const",.word v.name,.eq,.word "new",.word v.ctor,
    .lp,.word "new",.word "SharedArrayBuffer",.lp,.word v.ctor,.dot,
    .word "BYTES_PER_ELEMENT",.star,.number 5,.rp,.rp,.semi] t
  pure (v,t)

def make (t : Tokens) := create .cells t <|> create .words t

def handshake (v : View) (ts : Tokens) : Option Tokens := do
  let t ← take [.word v.name,.comma,.word "RUNNING",.comma] (← host "safeBroadcastAsync" ts)
  let t ← take [.rp,.dot,.word "then",.lp,.word "async"] (← AsyncAtomicPair.count v t)
  let t ← take [.lp,.word "agentCount",.rp] (← tight t)
  let t ← take [.arrow,.lc] (← tight t)
  let t ← take [.word "agentCount",.comma] (← AtomicImmediate.same t)
  annotation (← AsyncAtomicPair.count v t)

def notice (v : View) (index : Nat) : Read Nat := fun t => do
  let ⟨.number wanted,_⟩::t ← take [.word "Atomics",.dot,.word "notify",.lp,.word v.name,
    .comma,.number index,.rp,.comma] (← AtomicImmediate.same t) | none
  pure (wanted,← annotation t)

def assertion : Read Text := fun t => do
  let t ← take [.word "await"] (← AtomicImmediate.same t)
  let t ← take [.rp,.comma] (← host "getReportAsync" t)
  let (text,t) ← textToken t
  pure (text,← annotation t)

def continuation (v : View) : Read Program := fun ts => do
  let t ← handshake v ts
  let (one,t) ← notice v 1 t
  let (three,t) ← notice v 3 t
  let (two,t) ← notice v 2 t
  let (first,t) ← assertion t
  let (n0,t) ← notice v 0 t
  let (second,t) ← assertion t
  let t ← take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] t
  pure (⟨v,one,three,two,first,n0,second⟩,t)

theorem linked (ok : continuation v ts = some (p,t)) : p.view = v := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  cases ok
  rfl

def readProgram : Read Program := fun ts => do
  let t ← startup ts
  let (left,t) ← expand (t.length+1) true t
  let t ← again t
  let (right,t) ← expand (t.length+1) true t
  let (v,t) ← make t
  let _ ← verify v .a left
  let _ ← verify v .b right
  continuation v t

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

def Spawned (tokens : Tokens) (p : Program) (left right : Text) :=
  ∃ a b c d e, startup tokens = some a ∧ Expanded true a left b ∧
    again b = some c ∧ Expanded true c right d ∧ make d = some (p.view,e) ∧
    Verified p.view .a left ∧ Verified p.view .b right ∧
    continuation p.view e = some (p,[])

theorem generated (ok : parse tokens = some p) : ∃ left right, Spawned tokens p left right := by
  obtain ⟨a,start,more⟩ := unpack (consumed ok)
  obtain ⟨⟨left,b⟩,one,more⟩ := unpack more
  obtain ⟨c,other,more⟩ := unpack more
  obtain ⟨⟨right,d⟩,two,more⟩ := unpack more
  obtain ⟨⟨v,e⟩,last,more⟩ := unpack more
  obtain ⟨_,first,more⟩ := unpack more
  obtain ⟨_,second,done⟩ := unpack more
  have view := linked done
  subst v
  exact ⟨left,right,a,b,c,d,e,start,expanded one,other,expanded two,
    last,verified first,verified second,done⟩

end JsProof.Test262.AsyncAtomicLocation

import Test262AtomicSleepObservations
import Test262AtomicSleepLex

/-!
Recognize blocking source and its entire expanded child. Preserve both clock samples, the order of reports, both explicit arguments of notify and the missing count. Reject alternate callbacks and unconsumed input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicSleep
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (inspected Answer)
open AtomicAgent (View Steps)
open AtomicNotify (Effect Waiter)
open AtomicSuspend (admit resume2023 expiration syncTail2025 notified)
open AsyncAtomicWake (Action Mutation Store Actions Place fresh
  Clock Sample Measured limit branch branch_iff Branch reports traffic finish)
open AsyncAtomicExpiry (expired)
open AsyncAtomicWake (called saved)

open AsyncFromSync (take textToken)
open AtomicAgent (host expand)

def startup : Read View := fun ts => do
  let ((.small,some v),t) ← AtomicAgent.setup ts | none
  guard (v ≠ .short)
  pure (v,t)

def inspect (v : View) (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.lp,.word "sab",.rp,.lc] (← host "receiveBroadcast" t)
  let t ← take [.word "const",.word v.name,.eq,.word "new",.word v.ctor,.lp,
    .word "sab",.rp,.semi] t
  let t ← take [.word "Atomics",.dot,.word "add",.lp,.word v.name,.comma,.number 1,
    .comma,v.literal 1,.rp,.semi] t
  let t ← host "monotonicNow" (← take [.word "const",.word "before",.eq] t)
  let t ← take [.rp,.semi,.word "const",.word "unpark",.eq,
    .word "Atomics",.dot,.word "wait",.lp,.word v.name,.comma,.number 0,
    .comma,v.literal 0,.comma,.number 200,.rp,.semi] t
  let t ← host "monotonicNow" (← take [.word "const",.word "duration",.eq] t)
  let t ← take [.rp,.minus,.word "before",.semi] t
  let t ← take [.word "duration",.rp,.semi] (← host "report" t)
  let t ← take [.word "unpark",.rp,.semi] (← host "report" t)
  take [.rp,.semi,.rc,.rp,.semi] (← host "leaving" t)

def verify (v : View) (text : Text) : Option Unit := do
  let ts ← AtomicAgent.scanWorker text
  let [] ← inspect v ts | none
  pure ()

def args (v : View) (m : Mutation) : List Lexeme :=
  if m = .store then [v.literal hexWord] else m.arguments v

def changeAtZero (v : View) : Read Action
  | ⟨.word "Atomics",_⟩::⟨.dot,_⟩::⟨.word name,_⟩::ts => do
    let m ← AsyncAtomicWake.operation name
    let t ← take [.lp,.word v.name,.comma,.number 0,.comma] ts
    let t ← take (args v m) t
    pure (some m,← take [.rp,.semi] t)
  | t => some (none,t)

def comparisons : Read Text := fun t => do
  let t ← host "getReport" (← take [.word "const",.word "lapse",.eq] t)
  let (_,t) ← textToken (← take [.rp,.semi,.word "assert",.lp,.word "lapse",.word ">=",
    .word "TIMEOUT",.comma] t)
  let ([answer],t) ← AtomicAgent.readChecks .plain 2 (← take [.rp,.semi] t) | none
  pure (answer,t)

def continuation (v : View) : Read Program := fun ts => do
  let (true,t) ← AtomicAgent.broadcast v ts | none
  let (op,t) ← changeAtZero v t
  let (answer,t) ← comparisons t
  let (some ⟨.omitted,n⟩,t) ← AtomicAgent.notice v t | none
  pure (⟨v,op,answer,n⟩,t)

theorem linked (ok : continuation v ts = some (p,t)) : p.view = v := by
  obtain ⟨⟨b,_⟩,_,ok⟩ := unpack ok
  cases b with
  | false => cases ok
  | true =>
    obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
    obtain ⟨⟨a,_⟩,_,ok⟩ := unpack ok
    cases a with
    | none => cases ok
    | some a =>
      obtain ⟨limit,n⟩ := a
      cases limit <;> cases ok
      rfl

def readProgram : Read Program := fun ts => do
  let (v,ts) ← startup ts
  let (text,ts) ← expand .small (ts.length+1) true ts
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
  ∃ a b c ts, startup tokens = some (p.view,a) ∧ AtomicAgent.Expanded .small true a text b ∧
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
    exact ⟨text,a,b,c,ts,start,AtomicAgent.expanded build,next,safe,workerTokens,read,done⟩

end JsProof.Test262.AtomicSleep

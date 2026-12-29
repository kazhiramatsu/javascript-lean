import Test262AsyncAtomicWakeLex

/-!
Parse every setup, worker, mutation, report and assertion in order. The timeout substitution, width, argument positions and complete generated code are checked against the same source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicWake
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


open AsyncFromSync (take tight textToken)
open AtomicAgent (host expand)

def startup : Read View := fun ts => do
  let ((.small,some v),t) ← AsyncAtomicAgent.header ts | none
  guard (v ≠ .short)
  pure (v,t)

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
    .comma,v.literal 0,.comma,.number 200,.rp,.dot,.word "value",.semi] t
  let t ← host "monotonicNow" (← take [.word "const",.word "duration",.eq] t)
  let t ← take [.rp,.minus,.word "before",.semi] t
  let t ← take [.word "duration",.rp,.semi] (← host "report" t)
  let t ← take [.word "unpark",.rp,.semi] (← host "report" t)
  take [.rp,.semi,.rc,.rp,.semi] (← host "leaving" t)

def verify (v : View) (text : Text) : Option Unit := do
  let ts ← AtomicAgent.scanWorker text
  let [] ← inspect v ts | none
  pure ()

def operation : String → Option Mutation
  | "add" => some .add
  | "and" => some .band
  | "compareExchange" => some .compare
  | "exchange" => some .exchange
  | "or" => some .bor
  | "store" => some .store
  | "sub" => some .sub
  | "xor" => some .bxor
  | _ => none

def Mutation.arguments (m : Mutation) (v : View) :=
  match m with
  | .store => [v.literal 10]
  | .compare => [v.literal 0,.comma,v.literal 1]
  | _ => [v.literal 1]

def changeAtZero (v : View) : Read Action
  | ⟨.word "Atomics",_⟩::⟨.dot,_⟩::⟨.word name,_⟩::ts => do
    let m ← operation name
    let t ← take [.lp,.word v.name,.comma,.number 0,.comma] ts
    let t ← take (m.arguments v) t
    pure (some m,← take [.rp,.semi] t)
  | t => some (none,t)

def obtainReport (id : String) (t : Tokens) : Option Tokens := do
  let t ← host "getReportAsync" (← take [.word "const",.word id,.eq,.word "await"] t)
  take [.rp,.semi] t

def comparisons : Read Text := fun t => do
  let t ← obtainReport "lapse" t
  let (_,t) ← textToken (← take [.word "assert",.lp,.word "lapse",.word ">=",
    .word "TIMEOUT",.comma] t)
  let t ← obtainReport "result" (← take [.rp,.semi] t)
  let (answer,t) ← textToken (← take [.word "result",.comma] (← AtomicImmediate.same t))
  let (_,t) ← textToken (← take [.comma] t)
  pure (answer,← take [.rp,.semi] t)

def continuation (v : View) : Read Program := fun ts => do
  let t ← AsyncAtomicAgent.parent v ts
  let (op,t) ← changeAtZero v t
  let (answer,t) ← comparisons t
  let (some ⟨.omitted,n⟩,t) ← AtomicAgent.notice v t | none
  let t ← take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] t
  pure (⟨v,op,answer,n⟩,t)

theorem linked (ok : continuation v ts = some (p,t)) : p.view = v := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨⟨a,_⟩,_,ok⟩ := unpack ok
  cases a with
  | none => cases ok
  | some a =>
    obtain ⟨limit,n⟩ := a
    cases limit with
    | one => cases ok
    | omitted =>
      obtain ⟨_,_,ok⟩ := unpack ok
      cases ok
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

end JsProof.Test262.AsyncAtomicWake

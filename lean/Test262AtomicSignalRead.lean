import Test262AtomicSignalWorker

/-!
The main program and its expanded worker must agree on the backing layout, timeout, index selection, report order, count arguments and notification order. All templates consume both token streams completely.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicSignal
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AtomicWaitGate (Layout)

open AtomicAgent (Merge Ordered Together Limit Notice)
open AsyncAtomicWake (Sample Clock Measured)
open AsyncAtomicWoken (under timely)
open AsyncAtomicNotify (notifiedText)

open AsyncFromSync (take textToken)
open AtomicAgent (host)

def status : Read Text := fun t => do
  let t ← host "getReport" (← AtomicImmediate.same t)
  let (expected,t) ← textToken (← take [.rp,.comma] t)
  let (_,t) ← textToken (← take [.comma] t)
  pure (expected,← take [.rp,.semi] t)

def again (v : View) : Read Notice := fun t => do
  let (some n,t) ← AtomicAgent.notice v t | none
  pure (n,t)

def tail (v : View) (k : Style) : Read (Text × Option Notice) := fun t => do
  match k with
  | .renotify =>
    let (claim,t) ← status t
    let (n,t) ← again v t
    pure ((claim,some n),t)
  | .absent =>
    let (n,t) ← again v t
    let (claim,t) ← status t
    pure ((claim,some n),t)
  | .elapsed =>
    let t ← host "getReport" (← take [.word "const",.word "lapse",.eq] t)
    let t ← take [.rp,.semi,.word "assert",.lp,.word "lapse",.word "<",.word "TIMEOUT",.comma] t
    let (_,t) ← textToken t
    let (claim,t) ← status (← take [.rp,.semi] t)
    pure ((claim,none),t)

def continuation (v : View) (k : Style) : Read Program := fun t => do
  let (true,t) ← AtomicAgent.broadcast v t | none
  let (n,t) ← again v t
  let ((claim,second),t) ← tail v k t
  pure (⟨v,k,n,claim,second⟩,t)

theorem linked (ok : continuation v k ts = some (p,t)) :
    p.view = v ∧ p.style = k := by
  obtain ⟨⟨flag,_⟩,_,ok⟩ := unpack ok
  cases flag with
  | false => cases ok
  | true =>
    obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
    obtain ⟨⟨⟨_,_⟩,_⟩,_,ok⟩ := unpack ok
    cases ok
    exact ⟨rfl,rfl⟩

def readProgram : Read Program := fun ts => do
  let ((huge,prior),ts) ← startup ts
  let (worker,ts) ← expand huge (ts.length+1) true ts
  let (v,ts) ← AtomicAgent.afterStart prior ts
  let k := style huge v
  let _ ← verify v k worker
  continuation v k ts

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,rest⟩,read,done⟩ := unpack ok
  cases rest <;> cases done
  exact read

def Spawned (tokens : Tokens) (p : Program) (text : Text) :=
  ∃ prior a b c, startup tokens = some ((p.style.measures,prior),a) ∧
    Expanded p.style.measures true a text b ∧
    AtomicAgent.afterStart prior b = some (p.view,c) ∧
    p.style = style p.style.measures p.view ∧ p.style.delay = delay p.style.measures ∧
    Worker p.view p.style text ∧ continuation p.view p.style c = some (p,[])

theorem generated (ok : parse tokens = some p) : ∃ text, Spawned tokens p text := by
  obtain ⟨⟨⟨huge,prior⟩,a⟩,start,more⟩ := unpack (consumed ok)
  obtain ⟨⟨text,b⟩,build,more⟩ := unpack more
  obtain ⟨⟨v,c⟩,next,more⟩ := unpack more
  obtain ⟨_,check,rest⟩ := unpack more
  obtain ⟨view,kind⟩ := linked rest
  refine ⟨text,prior,a,b,c,?_⟩
  rw [kind,view,(aligns huge v).2]
  exact ⟨start,expanded build,next,rfl,(aligns huge v).1,verified check,rest⟩

end JsProof.Test262.AtomicSignal

import Test262AsyncAtomicExpiryObservation

/-!
Recognize an arbitrary nonempty sequence of awaited timeouts with two closed conversion methods. Reject a line terminator immediately after return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicExpiry
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicAgent (View Mail Event Steps Finished initial Ordered Merge Together counterLog sent)
open Async (Outcome)
open AsyncAtomicAgent (Work Ledger Job queue message unit value)
open AsyncAtomicNotify (Prototypes Exposed Present WaitState add sleeper)

open AsyncFromSync (take tight)
open AtomicAgent (host)

def lex := AtomicAgent.lex

def declare (name : String) (property : List Lexeme) (t : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word name,.eq,.lc] t
  let t ← take property t
  let t ← take [.lp,.rp,.lc,.word "return"] t
  take [.word "true",.semi,.rc,.rc,.semi] (← tight t)

def item (v : View) : Read Arg := fun ts => do
  let ts ← take [.word "await",.word "Atomics",.dot,.word "waitAsync",.lp,.word v.name]
    (← host "report" ts)
  let ts ← take [.comma,.number 0,.comma,v.literal 0,.comma] ts
  let (arg,ts) ← match ts with
    | ⟨.word "true",_⟩::rest => some (Arg.direct,rest)
    | ⟨.word "valueOf",_⟩::rest => some (.ordinary,rest)
    | ⟨.word "toPrimitive",_⟩::rest => some (.exotic,rest)
    | _ => none
  pure (arg,← take [.rp,.dot,.word "value",.rp,.semi] ts)

def items (v : View) : Nat → Read (List Arg)
  | 0,_ => none
  | n+1,t => do
    match item v t with
    | none => pure ([],t)
    | some (q,ts) =>
      let (tail,rest) ← items v n ts
      pure (q::tail,rest)

def receive (v : View) : Read (List Arg) := fun ts => do
  let ts ← declare "valueOf" [.word "valueOf"] ts
  let ts ← declare "toPrimitive" [.lb,.word "Symbol",.dot,.word "toPrimitive",.rb] ts
  let ts ← take [.word "async"] (← host "receiveBroadcast" ts)
  let ts ← take [.lp,.word "sab",.rp] (← tight ts)
  let ts ← take [.arrow,.lc] (← tight ts)
  let ts ← take [.word "const"] ts
  let ts ← take [.word v.name,.eq,.word "new",.word v.ctor,.lp,.word "sab",.rp,.semi] ts
  let ts ← take [.word "Atomics",.dot,.word "add",.lp,.word v.name,.comma,.number 1] ts
  let ts ← take [.comma,v.literal 1,.rp,.semi] ts
  let (actions,ts) ← items v (ts.length+1) ts
  let ts ← take [.rp,.semi,.rc,.rp,.semi] (← host "leaving" ts)
  pure (actions,ts)

def child (v : View) (text : Text) : Option (List Arg) := do
  let ts ← AtomicAgent.scanWorker text
  let (code,[]) ← receive v ts | none
  pure code

theorem checked (ok : child v text = some code) :
    (∀ u ∈ text, u < 128) ∧ ∃ ts,
      Numeral.Scanner.Stream.Scanned AtomicAgent.part false (text.map Char.ofNat) ts ∧
      receive v ts = some (code,[]) := by
  obtain ⟨ts,scan,ok⟩ := unpack ok
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact ⟨(AtomicAgent.worker_scanned scan).1,ts,(AtomicAgent.worker_scanned scan).2,read⟩

def continuation (v : View) (act : List Arg) : Read Program := fun ts => do
  let ts ← AsyncAtomicAgent.parent v ts
  let (xs,ts) ← AsyncAtomicFast.checks (ts.length+1) ts
  let (some post,ts) ← AtomicAgent.notice v ts | none
  let ts ← take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] ts
  pure (⟨v,act,xs,post⟩,ts)

theorem boundParent (ok : continuation v act ts = some (p,last)) :
    p.view = v ∧ p.args = act := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨⟨post,_⟩,_,ok⟩ := unpack ok
  cases post with
  | none => cases ok
  | some =>
    obtain ⟨_,_,ok⟩ := unpack ok
    cases ok
    exact ⟨rfl,rfl⟩

def header (ts : Tokens) : Option Tokens := do
  let (true,ts) ← AtomicWaitGate.announce ts | none
  host "start" (← take [.word "const",.word "RUNNING",.eq,.number 1,.semi] ts)

def readProgram : Read Program := fun ts => do
  let ts ← header ts
  let (text,ts) ← AtomicAgent.expand .plain (ts.length+1) true ts
  let (view,ts) ← AtomicAgent.afterStart none ts
  let body ← child view text
  continuation view body ts

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

def Spawned (tokens : Tokens) (p : Program) (text : Text) :=
  ∃ beginAt endAt rest ts, header tokens = some beginAt ∧
    AtomicAgent.Expanded .plain true beginAt text endAt ∧
    AtomicAgent.afterStart none endAt = some (p.view,rest) ∧
    (∀ u ∈ text, u < 128) ∧
    Numeral.Scanner.Stream.Scanned AtomicAgent.part false (text.map Char.ofNat) ts ∧
    receive p.view ts = some (p.args,[]) ∧
    continuation p.view p.args rest = some (p,[])

theorem generated (ok : parse tokens = some p) : ∃ text, Spawned tokens p text := by
  obtain ⟨a,start,more⟩ := unpack (consumed ok)
  obtain ⟨⟨text,b⟩,build,more⟩ := unpack more
  obtain ⟨⟨view,c⟩,next,more⟩ := unpack more
  obtain ⟨body,inner,done⟩ := unpack more
  obtain ⟨rfl,rfl⟩ := boundParent done
  obtain ⟨safe,ts,scan,childBody⟩ := checked inner
  exact ⟨text,a,b,c,ts,start,AtomicAgent.expanded build,next,safe,scan,childBody,done⟩

end JsProof.Test262.AsyncAtomicExpiry

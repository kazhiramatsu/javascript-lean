import Test262AsyncAtomicFastRun

/-!
Read both complete Scripts. A malformed candidate report or check can only stop the loop if the full trailing protocol is present at that position.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicFast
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
open AtomicImmediate (Context Timeout Dispatch Delay Answer Query Response Environment Responds)
open AsyncAtomicAgent (Work Ledger Job queue message unit value)

open AsyncFromSync (take tight)
open AtomicAgent (host)

def lex := AtomicAgent.lex

def parameter : Read Parameter
  | ⟨.comma,_⟩::⟨.minus,_⟩::⟨.number 5,_⟩::tail => some (.minusFive,tail)
  | t => do
    let (x,t) ← AtomicImmediate.readTimeout t
    pure (.argument x,t)

def item (v : View) : Read Report := fun ts => do
  let ts ← host "report" ts
  let (paused,ts) ← match ts with
    | ⟨.word "await",_⟩::more => some (true,more)
    | _ => some (false,ts)
  let ts ← take [.word "Atomics",.dot,.word "waitAsync",.lp,.word v.name] ts
  let (arg,ts) ← parameter (← take [.comma,.number 0,.comma,v.literal 0] ts)
  pure (⟨paused,arg⟩,← take [.rp,.dot,.word "value",.rp,.semi] ts)

def items (v : View) : Nat → Read (List Report)
  | 0,_ => none
  | n+1,t => do
    match item v t with
    | none => pure ([],t)
    | some (q,ts) =>
      let (tail,rest) ← items v n ts
      pure (q::tail,rest)

def receive (v : View) : Read Child := fun ts => do
  let (valueOf,ts) ← AtomicImmediate.definition .valueOf ts
  let (toString,ts) ← AtomicImmediate.definition .toString ts
  let (toPrimitive,ts) ← AtomicImmediate.definition .toPrimitive ts
  let ts ← take [.word "async"] (← host "receiveBroadcast" ts)
  let ts ← take [.lp,.word "sab",.rp] (← tight ts)
  let ts ← take [.arrow,.lc] (← tight ts)
  let ts ← take [.word "const"] ts <|> take [.word "var"] ts
  let ts ← take [.word v.name,.eq,.word "new",.word v.ctor,.lp,.word "sab",.rp,.semi] ts
  let ts ← take [.word "Atomics",.dot,.word "add",.lp,.word v.name,.comma,.number 1] ts
  let ts ← take [.comma,v.literal 1,.rp,.semi] ts
  let (actions,ts) ← items v (ts.length+1) ts
  let ts ← take [.rp,.semi,.rc,.rp,.semi] (← host "leaving" ts)
  pure (⟨⟨valueOf,toString,toPrimitive⟩,actions⟩,ts)

def child (v : View) (text : Text) : Option Child := do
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

def checks : Nat → Read (List Text)
  | 0,_ => none
  | n+1,t => do
    match AsyncAtomicAgent.assertion .plain t with
    | none => pure ([],t)
    | some (x,ts) =>
      let (tail,rest) ← checks n ts
      pure (x::tail,rest)

def continuation (v : View) (act : Child) : Read Program := fun ts => do
  let ts ← AsyncAtomicAgent.parent v ts
  let (xs,ts) ← checks (ts.length+1) ts
  let (some post,ts) ← AtomicAgent.notice v ts | none
  let ts ← take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] ts
  pure (⟨v,act,xs,post⟩,ts)

theorem linked (ok : continuation v act ts = some (p,last)) :
    p.view = v ∧ p.child = act := by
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
    receive p.view ts = some (p.child,[]) ∧
    continuation p.view p.child rest = some (p,[])

theorem generated (ok : parse tokens = some p) : ∃ text, Spawned tokens p text := by
  obtain ⟨a,start,more⟩ := unpack (consumed ok)
  obtain ⟨⟨text,b⟩,build,more⟩ := unpack more
  obtain ⟨⟨view,c⟩,next,more⟩ := unpack more
  obtain ⟨body,inner,done⟩ := unpack more
  obtain ⟨rfl,rfl⟩ := linked done
  obtain ⟨safe,ts,scan,childBody⟩ := checked inner
  exact ⟨text,a,b,c,ts,start,AtomicAgent.expanded build,next,safe,scan,childBody,done⟩

end JsProof.Test262.AsyncAtomicFast

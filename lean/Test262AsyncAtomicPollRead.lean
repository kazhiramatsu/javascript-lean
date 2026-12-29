import Test262AsyncAtomicPollBoot

/-!
Read the complete immediate-function or direct-declaration syntax, deadline test, clock calls, genuine wait arguments, subsequent assignment callback and the actual expected strings.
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

open AsyncFromSync (take tight textToken)
open AtomicAgent (host)

def part (line : Bool) (c : Char) (cs : Runtime.Input) :
    Option (Runtime.Lex.Part × Runtime.Input) :=
  match c,cs with
  | '>','='::_ | '>','>'::_ => none
  | '>',_ => some (.symbol (.word ">"),cs)
  | _,_ => AtomicAccess.part line c cs

def lex (s : String) : JsProof.Result Tokens :=
  match Numeral.Scanner.Stream.scan part (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => JsProof.reject "syntax" "unsupported polling token"

theorem scanned (tokens : lex s = .ok ts) :
    Numeral.Scanner.Stream.Scanned part false (bytes s) ts := by
  rw [lex] at tokens
  split at tokens
  next ok => cases tokens; exact Numeral.Scanner.Stream.sound ok
  next => cases tokens

def timer (k : Kind) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "let",.word "lifespan",.eq,.number 1000,.semi,
    .word "let",.word "start",.eq] ts
  let t ← take [.rp,.semi] (← host "monotonicNow" t)
  let t ← match k with
    | .single => some t
    | .group _ => take [.lp] t
  let t ← take [.word "function",.word "wait",.lp,.rp,.lc,.word "let",.word "elapsed",.eq] t
  let t ← take [.rp,.minus,.word "start",.semi] (← host "monotonicNow" t)
  let t ← take [.word "if",.lp,.word "elapsed",.word ">",.word "lifespan",.rp,.lc] t
  take [.word "$DONE",.lp,.str (ascii "Test timed out"),.rp,.semi,.word "return",.semi,.rc,
    .word "if",.lp] t

def repeatAfter (k : Kind) (t : Tokens) : Option Tokens := do
  let t ← take [.word "$DONE",.lp,.rp,.semi,.word "return",.semi,.rc] t
  let t ← take [.word "wait",.comma,.number 0,.rp,.semi,.rc] (← host "setTimeout" t)
  match k with
  | .single => take [.word "wait",.lp,.rp,.semi] t
  | .group _ => take [.rp,.lp,.rp,.semi] t

def one : Read Program := fun ts => do
  let t ← take [.word "let",.lc,.word "async",.comma,.word "value",.rc,.eq] ts
  let t ← take [.word "Atomics",.dot,.word "waitAsync",.lp,.word "i32a",.comma,.number 0,
    .comma,.number 0,.comma,.number 1,.rp,.semi] t
  let t ← take [.word "let",.word "outcome",.eq,.word "null",.semi] t
  let (expected,t) ← textToken (← take [.word "outcome",.same] (← timer .single t))
  let t ← repeatAfter .single (← take [.rp,.lc] t)
  let t ← take [.word "value",.dot,.word "then",.lp,.word "result"] t
  let t ← take [.arrow,.lp,.word "outcome",.eq,.word "result",.rp,.comma,.word "$DONE",
    .rp,.semi] (← tight t)
  pure (⟨.single,[expected]⟩,t)

def comparison (i : Nat) : Read Text := fun ts => do
  let t ← take [.word "outcomes",.lb,.number i,.rb,.comma] (← AtomicImmediate.same ts)
  let (text,t) ← textToken t
  let (_,t) ← textToken (← take [.comma] t)
  pure (text,← take [.rp,.semi] t)

def item (v : Layout) (arg : String) (ts : Tokens) : Option Tokens := do
  let zero := if v.big then Lexeme.word "0n" else .number 0
  take [.word "Atomics",.dot,.word "waitAsync",.lp,.word v.name,.comma,.number 0,
    .comma,zero,.comma,.word arg,.rp,.dot,.word "value"] ts

def three (big : Bool) : Read Program := fun ts => do
  let kind := Kind.group big
  let t ← AsyncAtomicExpiry.declare "valueOf" [.word "valueOf"] ts
  let t ← AsyncAtomicExpiry.declare "toPrimitive" [.lb,.word "Symbol",.dot,.word "toPrimitive",.rb] t
  let t ← take [.word "let",.word "outcomes",.eq,.lb,.rb,.semi] t
  let t ← take [.word "outcomes",.dot,.word "length",.rp,.lc] (← timer kind t)
  let (x,t) ← comparison 0 t
  let (y,t) ← comparison 1 t
  let (z,t) ← comparison 2 t
  let t ← take [.word "Promise",.dot,.word "all",.lp,.lb] (← repeatAfter kind t)
  let t ← item kind.layout "true" t
  let t ← item kind.layout "valueOf" (← take [.comma] t)
  let t ← item kind.layout "toPrimitive" (← take [.comma] t)
  let t ← take [.rb] t <|> take [.comma,.rb] t
  let t ← take [.rp,.dot,.word "then",.lp,.word "results"] t
  let t ← take [.arrow] (← tight t)
  let assignment := [Lexeme.word "outcomes",.eq,.word "results"]
  let t ← take assignment t <|> take (.lp::assignment ++ [.rp]) t
  pure (⟨kind,[x,y,z]⟩,← take [.comma,.word "$DONE",.rp,.semi] t)

def readProgram : Read Program := fun ts => do
  let (true,t) ← AtomicWaitGate.announce ts | none
  let (layout,t) ← AtomicWaitGate.readLayout t
  match layout with
  | ⟨false,true,8⟩ => one t
  | ⟨big,true,4⟩ => three big t
  | _ => none

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.AsyncAtomicPoll

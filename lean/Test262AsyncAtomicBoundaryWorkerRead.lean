import Test262AsyncAtomicBoundaryLex

/-!
The cooked worker text is read as a self-invoking async arrow with a private shared block. Reject a line terminator before each arrow. The omitted semicolon before a report requires a preceding line terminator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicBoundary
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicViews (Generator Shape span History Instruction Boundary Accessed memory)
open Objects.TypedArrays (Element Witness)
open TypedArrayResize (format)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicImmediate (Answer)
open AsyncFromSync (take tight textToken)
open AtomicAgent (host)

def asyncBody (t : Tokens) : Option Tokens := do
  let t ← take [.word "async"] t
  let t ← take [.lp,.rp] (← tight t)
  take [.arrow,.lc] (← tight t)

def shape : Read Generator := fun t => do
  let t ← take [.lp,.lc] t
  let t ← tight (← take [.word "valueOf",.colon,.lp,.rp] t)
  pure (.object .callFirst,← take [.arrow,.number 0,.rc,.rp] t)

def fallback : Read Generator := fun t => do
  let t ← tight (← take [.lp,.lc,.word "toString",.colon,.lp,.rp] t)
  pure (.object .callSecond,← take [.arrow,.str [48],.comma,.word "valueOf",.colon,
    .word "false",.rc,.rp] t)

def generator : Read Generator := fun t => do
  let t ← tight (← take [.lp,.word "view",.rp] t)
  let t ← take [.arrow] t
  match t with
  | ⟨.number 0,_⟩::rest => pure (.negativeZero,← take [.word "/",.minus,.number 1] rest)
  | ⟨.str [45,48],_⟩::rest => pure (.minusText,rest)
  | ⟨.word "view",_⟩::rest => pure (.last,← take [.dot,.word "length",.minus,.number 1] rest)
  | _ => shape t <|> fallback t

def indices : Nat → Read (List Generator)
  | 0,_ => none
  | fuel+1,t => do
    let (g,t) ← generator t
    match t with
    | ⟨.rb,_⟩::t => pure ([g],t)
    | ⟨.comma,_⟩::t => do
      let (gs,t) ← indices fuel t
      pure (g::gs,t)
    | _ => none

def arg (big : Bool) (n : Nat) : Lexeme := if big then .word (toString n) else .number n

def header : Read (Bool × List Generator) := fun t => do
  let t ← asyncBody (← take [.lp] t)
  let t ← take [.word "var",.word "sab",.eq,.word "new",.word "SharedArrayBuffer",.lp] t
  let (big,t) ← match t with
    | ⟨.number 2048,_⟩::t => some (true,t)
    | ⟨.number 1024,_⟩::t => some (false,t)
    | _ => none
  let t ← take [.rp,.semi,.word "var",.word "good_indices",.eq,.lb] t
  let (gs,t) ← indices 12 t
  let ctor := if big then "BigInt64Array" else "Int32Array"
  let t ← take [.semi,.word "var",.word "view",.eq,.word "new",.word ctor,.lp,
      .word "sab",.comma,.number 32,.comma,.number 20,.rp,.semi] t
  let t ← take [.word "view",.lb,.number 0,.rb,.eq,arg big 0,.semi] t
  pure ((big,gs),t)

def direct (big : Bool) (label v : Nat) (t : Tokens) : Option Tokens := do
  let t ← take [.str [label,32],.plus,.lp,.word "await",.word "Atomics",.dot,
    .word "waitAsync",.lp,.word "view",.comma,.number 0,.comma,arg big v,.comma,
    .number 0,.rp,.dot,.word "value",.rp,.rp] (← host "report" t)
  match t with
  | ⟨.semi,_⟩::t => some t
  | ⟨.word "$262",true⟩::_ => some t
  | _ => none

def body (big : Bool) (t : Tokens) : Option Tokens := do
  let t ← direct big 65 0 t
  let t ← direct big 66 37 t
  let t ← take [.word "const",.word "results",.eq,.lb,.rb,.semi,
    .word "for",.lp,.word "let",.word "IdxGen",.word "of",.word "good_indices",.rp,.lc] t
  let t ← take [.word "let",.word "Idx",.eq,.word "IdxGen",.lp,.word "view",.rp,.semi] t
  let t ← take [.word "view",.dot,.word "fill",.lp,arg big 0,.rp,.semi] t
  let t ← take [.word "Atomics",.dot,.word "store",.lp,.word "view",.comma,
    .word "Idx",.comma,arg big 37,.rp,.semi] t
  let t ← take [.word "results",.dot,.word "push",.lp,.word "await",.word "Atomics",.dot,
    .word "waitAsync",.lp,.word "view",.comma,.word "Idx",.comma,arg big 0,
    .rp,.dot,.word "value",.rp,.semi,.rc] t
  let t ← take [.str [67,32],.plus,.word "results",.dot,.word "join",.lp,.str [44],
    .rp,.rp,.semi] (← host "report" t)
  take [.rp,.semi,.rc,.rp,.lp,.rp,.semi] (← host "leaving" t)

def worker (text : Text) : Option (Bool × List Generator) := do
  let t ← scanWorker text
  let ((big,gs),t) ← header t
  let [] ← body big t | none
  pure (big,gs)

theorem worker_consumed (ok : worker text = some (big,gs)) :
    ∃ ts t, scanWorker text = some ts ∧ header ts = some ((big,gs),t) ∧
      body big t = some [] := by
  obtain ⟨ts,scan,ok⟩ := unpack ok
  obtain ⟨⟨⟨b,xs⟩,t⟩,head,ok⟩ := unpack ok
  obtain ⟨tail,last,ok⟩ := unpack ok
  cases tail with
  | nil => cases ok; exact ⟨ts,t,scan,head,last⟩
  | cons => cases ok

end JsProof.Test262.AsyncAtomicBoundary

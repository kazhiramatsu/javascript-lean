import Test262AtomicViewsLex

/-!
Two buffers are constructed once. The factory filter, nonzero offset, length,
index variable and control reads are explicit. Assertion messages are data and
play no role in deciding equality.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicViews
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Objects.TypedArrays (Element View Witness Fixed)
open Objects.DataViews (Bytes Span Format residue)
open TypedArrayResize (format)
open AtomicCell (Scalar Step Reply Record Transfer Serial lane)

open AsyncFromSync (take textToken)

def fixture : Read Bool := fun t => do
  let t ← take [.word "sab",.eq,.word "new",.word "SharedArrayBuffer",.lp]
    (← AtomicAccess.varConst t)
  let t ← take [.number 1024,.rp,.semi] t
  let t ← take [.word "ab",.eq,.word "new",.word "ArrayBuffer",.lp]
    (← AtomicAccess.varConst t)
  let t ← match t with
    | ⟨.number 16,_⟩::rest => some rest
    | _ => take [.word "BigInt64Array",.dot,.word "BYTES_PER_ELEMENT",.star,.number 2] t
  let t ← take [.rp,.semi] t
  let (big,t) ← match t with
    | ⟨.word "testWithBigIntTypedArrayConstructors",_⟩::rest => pure (true,rest)
    | _ => do
      let t ← take [.word "views",.eq,.word "nonClampedIntArrayConstructors",.dot]
        (← AtomicAccess.varConst t)
      let t ← take [.word "slice",.lp,.rp,.semi,.word "testWithTypedArrayConstructors"] t
      pure (false,t)
  let t ← take [.lp,.word "function",.lp,.word "TA",.rp,.lc] t
  let t ← take [.word "view",.eq,.word "new",.word "TA",.lp] (← AtomicAccess.varConst t)
  let t ← take [.word "sab",.comma,.number 32,.comma,.number 20,.rp,.semi] t
  let t ← take [.word "control",.eq,.word "new",.word "TA",.lp] (← AtomicAccess.varConst t)
  pure (big,← take [.word "ab",.comma,.number 0,.comma,.number 2,.rp,.semi] t)

def finish (big : Bool) (t : Tokens) := do
  let target := if big then "null" else "views"
  let t ← take [.rc,.comma,.word target,.comma,.lb] t
  take [.str (ascii "passthrough"),.rb,.rp,.semi] t

def indexed : Read Nat := fun t => do
  let ⟨.number i,_⟩::t ← take [.word "view",.lb] t | none
  pure (i,← take [.rb] t)

def sample := take [.word "control",.lb,.number 0,.rb]
def same := take [.word "assert",.dot,.word "sameValue",.lp]

def assignment : Read Instruction := fun t => do
  match t with
  | ⟨.word "control",_⟩::_ =>
    let (x,t) ← scalar (← take [.eq] (← sample t))
    pure (.sample x,← take [.semi] t)
  | _ =>
    let (i,t) ← indexed t
    let (x,t) ← scalar (← take [.eq] t)
    pure (.shared i (.write false x) .discard,← take [.semi] t)

def measured : Read (Nat × Step) := fun t => do
  match t with
  | ⟨.word "view",_⟩::_ =>
    let (i,t) ← indexed t
    pure ((i,.read false),t)
  | _ =>
    let (op,t) ← method t
    let ⟨.number i,_⟩::t := t | none
    let (step,t) ← callStep op t
    pure ((i,step),t)

def message : Read Text := fun t => do
  let (msg,t) ← textToken (← take [.comma] t)
  pure (msg,← take [.rp,.semi] t)

def expectation : Read Expect := fun t => do
  let t ← take [.comma] t
  match t with
  | ⟨.word "control",_⟩::_ =>
    let (msg,t) ← message (← sample t)
    pure (.control msg,t)
  | _ =>
    let (x,t) ← scalar t
    let (msg,t) ← message t
    pure (.literal x msg,t)

def assertion : Read Instruction := fun t => do
  let ((i,step),t) ← measured (← same t)
  let (check,t) ← expectation t
  pure (.shared i step check,t)

def front : Nat → Read (List Instruction)
  | 0,_ => none
  | fuel+1,t => do
    match t with
    | ⟨.word "testWithAtomicsInBoundsIndices",_⟩::_ => pure ([],t)
    | _ =>
      let (x,t) ← match t with
        | ⟨.word "assert",_⟩::_ => assertion t
        | _ => assignment t
      let (xs,t) ← front fuel t
      pure (x::xs,t)

end JsProof.Test262.AtomicViews

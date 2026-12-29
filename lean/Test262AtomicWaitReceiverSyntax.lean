import Test262AtomicWaitReceiverRun
import Test262TemplateValuesLex

/-!
Fixed lexical bindings and explicit helper selection. The detachment handler has one catch binding, a strict interpolation and no fallthrough if the host call throws.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWaitReceiver
open Objects.TypedArrays (Element Fixed Witness Capacity)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text)
open AtomicAccess (Target Request Location Fault Read)
open TypedArrayStates (Layout targetId bufferId)

open AsyncFromSync (take tight)

/-- The template scanner is needed only when the helper's catch block
contains an interpolated diagnostic. Both scanners read the same bytes. -/
def lex (s : String) : Result Tokens :=
  match AtomicAccess.lex s with
  | .ok ts => .ok ts
  | .error _ => TemplateValues.lex s

theorem scanned (ok : lex s = .ok ts) :
    Numeral.Scanner.Stream.Scanned AtomicAccess.part false (bytes s) ts ∨
    TemplateValues.Scanner.Scanned [] false (bytes s) ts := by
  rw [lex] at ok
  cases h : AtomicAccess.lex s <;> rw [h] at ok
  · exact Or.inr (TemplateValues.scanned ok)
  · cases ok; exact Or.inl (AtomicAccess.scanned h)

def viewName : String → Option Name
  | "i32a" => some .i32a
  | "i64a" => some .i64a
  | _ => none

def typed : String → Option Element
  | "Int8Array" => some .int8
  | "Int16Array" => some .int16
  | "Int32Array" => some .int32
  | "Uint8Array" => some .uint8
  | "Uint16Array" => some .uint16
  | "Uint32Array" => some .uint32
  | "Uint8ClampedArray" => some .clamped
  | "Float16Array" => some .float16
  | "Float32Array" => some .float32
  | "Float64Array" => some .float64
  | "BigInt64Array" => some .bigInt64
  | "BigUint64Array" => some .bigUint64
  | _ => none

def scale : Read Nat
  | ⟨.star,_⟩::⟨.number n,_⟩::t =>
    if n = 2 ∨ n = 4 ∨ n = 8 then some (n,t) else none
  | t => some (1,t)

def size : Read (Element × Nat) := fun t => do
  let ⟨.word cls,_⟩::t := t | none
  let e ← typed cls
  let (n,t) ← scale (← take [.dot,.word "BYTES_PER_ELEMENT"] t)
  pure ((e,n),t)

def arraySpec : Read ArraySpec := fun t => do
  let ⟨.word cls,_⟩::t ← take [.word "new"] t | none
  let (shared,t) ← AtomicWaitGate.sharedName (← take [.lp,.word "new"] t)
  let ((e,n),t) ← size (← take [.lp] t)
  guard (cls = e.name)
  pure (⟨e,shared,n⟩,← take [.rp,.rp,.semi] t)

def storage : Read Setup := fun t => do
  match t with
  | ⟨.word "const",_⟩::⟨.word name,_⟩::⟨.eq,_⟩::⟨.word "new",line⟩::more =>
    if name == "sab" || name == "nonsab" then do
      let (shared,t) ← AtomicWaitGate.sharedName more
      guard (shared = (name == "sab"))
      let ((e,n),t) ← size (← take [.lp] t)
      pure (.buffer shared (e.bytes*n),← take [.rp,.semi] t)
    else do
      let name ← viewName name
      let (spec,t) ← arraySpec (⟨.word "new",line⟩::more)
      pure (.view name spec,t)
  | _ => pure (.plain,t)

def readDetach (setup : Setup) : Read Bool := fun t => do
  match t with
  | ⟨.word "try",_⟩::more =>
    let .view name _ := setup | none
    let t ← take [.lc,.word "$DETACHBUFFER",.lp,.word name.label,.dot,.word "buffer"] more
    let t ← take [.rp,.semi,.rc,.word "catch",.lp,.word "error",.rp] t
    let t ← take [.lc,.word "throw"] t
    let t ← take [.word "new",.word "Test262Error",.lp] (← tight t)
    let ((intro,.hole),t) ← TemplateValues.Read.segment true t | none
    guard (intro.cooked = some (ascii "An unexpected error occurred when detaching ArrayBuffer: "))
    let t ← take [.word "error",.dot,.word "message"] t
    let ((outro,.final),t) ← TemplateValues.Read.segment false t | none
    guard (outro.cooked = some [])
    pure (true,← take [.rp,.semi,.rc] t)
  | _ => pure (false,t)

def readContext : Read Context := fun t => do
  let (header,t) ← AtomicWaitGate.announce t
  let (start,t) ← storage t
  let (.single true,t) ← AtomicWaitGate.declarations t | none
  let (detached,t) ← readDetach start t
  pure (⟨header,start,detached⟩,t)

end JsProof.Test262.AtomicWaitReceiver

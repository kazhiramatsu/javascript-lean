import Test262AtomicCapturedRun

/-!
Each callback mutates exactly the named backing buffer and returns zero. Throwing conversions use the count or the value and timeout bindings. The last assertion reads that same buffer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicCaptured
open Objects.TypedArrays (Element Fixed Witness Capacity)
open Objects.DataViews (Format Span Bytes zeros)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text)
open AtomicAccess (Target Request Location Fault Read)
open TypedArrayStates (Layout targetId bufferId)
open TypedArraySetup (Extent)
open AtomicCell (Step Call Log)

open AsyncFromSync (take tight)
abbrev lex := AtomicAccess.lex

def storage : Read Change := fun t => do
  let ⟨.word name,_⟩::t ← take [.word "var"] t | none
  let (shared,t) ← (do
    let t ← take [.eq,.word "new"] t
    match t with
    | ⟨.word "SharedArrayBuffer",_⟩::tail => pure (true,tail)
    | ⟨.word "ArrayBuffer",_⟩::tail => pure (false,tail)
    | _ => none)
  let ⟨.number n,_⟩::t ← take [.lp] t | none
  let (change,t) ← (do
    if name = "ab" then
      guard (!shared && n == 4)
      pure (Change.detach,t)
    else
      let t ← take [.comma,.lc,.word "maxByteLength",.colon,.number 4,.rc] t
      if shared then
        guard (n = 0)
        pure (Change.grow,t)
      else
        guard (n = 0 ∨ n = 4)
        pure (if n == 0 then Change.resize else Change.shrink,t))
  guard (name = change.name)
  let t ← take [.rp,.semi,.word "var",.word "ta",.eq,.word "new"] t
  let t ← take [.word "Int32Array",.lp,.word name,.rp,.semi] t
  pure (change,t)

def valueOf (name : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word "var",.word name,.eq,.lc] t
  take [.word "valueOf",.lp,.rp,.lc] t

def conversion (change : Change) (t : Tokens) : Option Tokens := do
  let t ← valueOf "index" t
  let t ← match change with
    | .detach => take [.word "$DETACHBUFFER",.lp,.word "ab",.rp,.semi] t
    | other =>
      let method := if other.shared then "grow" else "resize"
      take [.word other.name,.dot,.word method,.lp,.number (byteLength other.last),.rp,.semi] t
  let t ← take [.word "return"] t
  take [.number 0,.semi,.rc,.rc,.semi] (← tight t)

def poison (name : String) (t : Tokens) : Option Tokens := do
  let t ← valueOf name t
  let t ← tight (← take [.word "throw"] t)
  let t ← take [.word "new",.word "Test262Error",.lp] t
  let label := GeneratorMeta.ascii ("Unexpected " ++ name ++ " coercion")
  take [.str label,.rp,.semi,.rc,.rc,.semi] t

def declaration : Read (Option Bool)
  | ⟨.word "var",line⟩::⟨.word name,next⟩::rest => do
    let t := (⟨.word "var",line⟩::⟨.word name,next⟩::rest : Tokens)
    if name = "count" then pure (some true,← poison "count" t)
    else pure (some false,← poison "timeout" (← poison "value" t))
  | t => some (none,t)

def assertion : Read Form := fun t => do
  let (decl,t) ← declaration t
  let t ← take [.word "assert",.dot] t
  match decl with
  | none =>
    let t ← take [.word "sameValue",.lp,.word "Atomics",.dot,.word "notify"] t
    let t ← take [.lp,.word "ta",.comma,.word "index",.rp,.comma] t
    pure (.missing,← take [.number 0,.rp,.semi] t)
  | some notify =>
    let t ← take [.word "throws",.lp,.word "RangeError",.comma,.word "function"] t
    let t ← take [.lp,.rp,.lc,.word "Atomics",.dot] t
    let ⟨.word method,_⟩::t := t | none
    let t ← take [.lp,.word "ta",.comma,.word "index",.comma] t
    let (form,t) ← match method,notify with
      | "notify",true => do pure (Form.count,← take [.word "count"] t)
      | "wait",false => do pure (Form.wait,← take [.word "value",.comma,.word "timeout"] t)
      | "waitAsync",false => do pure (Form.waitAsync,← take [.word "value",.comma,.word "timeout"] t)
      | _,_ => none
    pure (form,← take [.rp,.semi,.rc,.rp,.semi] t)

def readProgram : Read Program := fun t => do
  let (change,t) ← storage t
  let (form,t) ← assertion (← conversion change t)
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] t
  let t ← take [.word change.name,.dot,.word "byteLength",.comma] t
  let ⟨.number length,_⟩::t := t | none
  pure (⟨change,form,length⟩,← take [.rp,.semi] t)

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.AtomicCaptured

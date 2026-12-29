import Test262GradualUnderflowLiteral

/-!
The script has two fixed loops, no extra declarations, and complete Test262Error diagnostics. Read the six floating-point inputs, including the loop factors. Check the size and indices literally and enforce the line restriction on each postfix update and throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GradualUnderflow
open Values (Text Number)
open Values.Binary64 (infinity unit units)
open Decimal (scale scale_pos)
open GeneratorMeta (V key num unpack repack)
open AnnexProperty (allowed permit)

structure Program where
  one : Literal
  factor : Literal
  minimum : Literal
  multiplier : Literal
  maximum : Literal
  overflow : Literal
  deriving Lean.ToExpr

open AsyncFromSync (take textToken tight)
namespace Parser

def forward (ts : Tokens) : Option (Literal × Literal × Tokens) := do
  let (first,t) ← constant (← take [.word "var",.word "value",.eq] ts)
  let t ← take [.semi,.word "var",.word "floatValues",.eq,.word "new",.word "Array"] t
  let t ← take [.lp,.word "1076",.rp,.semi,.word "for",.lp] t
  let t ← take [.word "var",.word "power",.eq,.word "0",.semi] t
  let t ← take [.word "power",.word "<=",.word "1075",.semi,.word "power"] t
  let t ← take [.increment,.rp,.lc,.word "floatValues",.lb,.word "power",.rb] (← tight t)
  let t ← take [.eq,.word "value",.semi,.word "value",.eq,.word "value",.star] t
  let (step,t) ← constant t
  pure (first,step,← take [.semi,.rc] t)

def message (t : Tokens) : Option Tokens := do
  let t ← take [.rp,.lc,.word "throw"] t
  let t ← take [.word "new",.word "Test262Error",.lp] (← tight t)
  let (_,t) ← textToken t
  pure t

def finish (t : Tokens) := take [.rp,.semi,.rc] t

def slots (t : Tokens) : Option (Literal × Tokens) := do
  let t ← take [.word "if",.lp,.word "floatValues",.lb,.word "1075",.rb] t
  let t ← finish (← message (← take [.word "!==",.word "0"] t))
  let t ← take [.word "if",.lp,.word "floatValues",.lb,.word "1074",.rb,.word "!=="] t
  let (minimum,t) ← constant t
  let t ← take [.plus,.word "floatValues",.lb,.word "1074",.rb] (← message t)
  pure (minimum,← finish t)

def reverse (t : Tokens) : Option (Literal × Tokens) := do
  let t ← take [.word "for",.lp,.word "var",.word "index",.eq,.word "1074",.semi] t
  let t ← take [.word "index",.word ">",.word "0",.semi,.word "index"] t
  let t ← take [.word "--",.rp,.lc] (← tight t)
  let t ← take [.word "if",.lp,.word "floatValues",.lb,.word "index",.rb,.same,.word "0"] t
  let (_,t) ← textToken (← take [.plus,.word "index",.plus] (← message t))
  let t ← take [.word "if",.lp,.word "floatValues",.lb,.word "index",.minus,.word "1",.rb] (← finish t)
  let t ← take [.word "!==",.lp,.word "floatValues",.lb,.word "index",.rb,.star] t
  let (twice,t) ← constant t
  let t ← take [.plus,.word "index"] (← message (← take [.rp] t))
  pure (twice,← take [.rc] (← finish t))

def limits (t : Tokens) : Option (Literal × Literal) := do
  let (top,t) ← constant (← take [.word "if",.lp,.bang,.lp] t)
  let t ← finish (← message (← take [.word "<",.word "Infinity",.rp] t))
  let (above,t) ← constant (← take [.word "if",.lp,.bang,.lp] t)
  let t ← finish (← message (← take [.same,.plus,.word "Infinity",.rp] t))
  guard (t.isEmpty)
  pure (top,above)

end Parser

def parse (ts : Tokens) : Option Program := do
  let (one,factor,t) ← Parser.forward ts
  let (minimum,t) ← Parser.slots t
  let (multiplier,t) ← Parser.reverse t
  let (maximum,overflow) ← Parser.limits t
  pure ⟨one,factor,minimum,multiplier,maximum,overflow⟩

end JsProof.Test262.GradualUnderflow

import Test262FunctionBuiltinPrototypeLex

/-! Read both actual operands and the user-supplied expectations.
The last diagnostic string has no effects. No assertion is skipped. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBuiltinPrototype
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Properties (Method Table intrinsicArity standard)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open Values (Number)

structure Expectations where
  own : Bool
  prop : Bool
  deriving Repr, Lean.ToExpr

structure Types where
  callable : Text
  other : Text
  deriving Repr, Lean.ToExpr

structure Program where
  proto : Expectations
  types : Types
  globalsExpected : Expectations
  math : Bool
  deriving Repr, Lean.ToExpr

def answer : Tokens → Option (Bool × Tokens)
  | ⟨.word "true",_⟩::t => some (true,t)
  | ⟨.word "false",_⟩::t => some (false,t)
  | _ => none

def undef : Tokens → Option (Bool × Tokens)
  | ⟨.word "undefined",_⟩::t => some (true,t)
  | ⟨.word "null",_⟩::t => some (false,t)
  | _ => none

def pair (access : List Lexeme) (t : Tokens) : Option (Expectations × Tokens) := do
  let t ← take access (← same t)
  let (own,t) ← answer (← take [.dot,.word "hasOwnProperty",.lp,.str (ascii "prototype"),
    .rp,.comma] t)
  let t ← take access (← same (← take [.rp,.semi] t))
  let (prop,t) ← undef (← take [.dot,.word "prototype",.comma] t)
  return (⟨own,prop⟩,← take [.rp,.semi] t)

def constructorLoop (t : Tokens) : Option (Types × Tokens) := do
  let t ← header "builtin_ctors" (← ctors t)
  let t ← take [.word "var",.word "c",.eq,.word "builtin_ctors",.lb,.word "i",.rb,.semi] t
  let t ← take [.word "typeof",.word "c",.dot,.word "prototype",.comma,.lp,.word "c",
    .same,.word "Function",.rp,.word "?"] (← same t)
  let (yes,t) ← text t
  let (no,t) ← text (← take [.colon] t)
  let t ← same (← take [.rp,.semi] t)
  return (⟨yes,no⟩,← take [.word "c",.dot,.word "prototype",.dot,.word "constructor",
    .comma,.word "c",.rp,.semi,.rc] t)

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "undefined",.comma,.word "void",.number 0,.rp,.semi] (← same ts)
  let (p,t) ← pair [.word "Function",.dot,.word "prototype"] t
  let (types,t) ← constructorLoop t
  let t ← header "builtin_funcs" (← funcs t)
  let (g,t) ← pair [.word "builtin_funcs",.lb,.word "i",.rb] t
  let t ← header "names" (← collect "Math" (← take [.rc] t))
  let t ← take [.word "var",.word "m",.eq,.word "Math",.lb,.word "names",.lb,.word "i",
    .rb,.rb,.semi] t
  let t ← same (← functionTest "m" t)
  let (math,t) ← undef (← take [.word "m",.dot,.word "prototype",.comma] t)
  let t ← same (← take [.rp,.semi,.rc] t)
  let (_,t) ← text (← take [.number 0,.comma,.number 0,.comma] t)
  let [] ← take [.rp,.semi] t | none
  return ⟨p,types,g,math⟩

end JsProof.Test262.FunctionBuiltinPrototype

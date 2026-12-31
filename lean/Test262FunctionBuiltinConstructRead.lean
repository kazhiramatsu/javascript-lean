import Test262FunctionBuiltinConstructRealm

/-! The only free expected operand is the error class. Check both
function bodies, all three direct receivers, both dense arrays, each
callback argument, the continue branch and end of input. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBuiltinConstruct
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Properties (Method Table intrinsicArity standard)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open Values (Number)
open FunctionBuiltinPrototype (Tag constructors Visits visits globals functionPrototype)

open FunctionBuiltinPrototype (take collect header ge functionTest ctors funcs)
abbrev scheme := FunctionBuiltinPrototype.scheme
abbrev piece := FunctionBuiltinPrototype.piece
abbrev plain := FunctionBuiltinPrototype.plain
abbrev lexAll := FunctionBuiltinPrototype.lexAll

theorem lexed {s ts} (spelling : plain s = true) (ok : SmScanner.lex scheme s = .ok ts) :
    lexAll s = .ok ts := FunctionBuiltinPrototype.lexed spelling ok

inductive Program where
  | typeError | rangeError | referenceError | syntaxError
  deriving Repr, Lean.ToExpr

def expected : Tokens → Option (Program × Tokens)
  | ⟨.word "TypeError",_⟩::t => some (.typeError,t)
  | ⟨.word "RangeError",_⟩::t => some (.rangeError,t)
  | ⟨.word "ReferenceError",_⟩::t => some (.referenceError,t)
  | ⟨.word "SyntaxError",_⟩::t => some (.syntaxError,t)
  | _ => none

def procedure (f x : String) :=
  take [.word "function",.word f,.lp,.word x,.rp,.lc]

def invoke (f : String) (xs : List Lexeme) :=
  take ([.word f,.lp] ++ xs ++ [.rp,.semi])

def probe (t : Tokens) : Option (Program × Tokens) := do
  let t ← procedure "checkMethod" "method" t
  let (p,t) ← expected (← take [.word "assert",.dot,.word "throws",.lp] t)
  let t ← take [.comma,.word "function",.lp,.rp,.lc,.word "new",.word "method",
    .lp,.rp,.semi,.rc,.rp,.semi,.rc] t
  return (p,t)

def survey (t : Tokens) : Option Tokens := do
  let t ← header "names" (← collect "proto" (← procedure "checkMethods" "proto" t))
  let t ← take [.word "var",.word "name",.eq,.word "names",.lb,.word "i",.rb,.semi] t
  let t ← take [.word "if",.lp,.lb,.str (ascii "constructor"),.comma,.str (ascii "arguments"),
    .comma,.str (ascii "caller"),.rb,.dot,.word "indexOf",.lp,.word "name",.rp,ge,
    .number 0,.rp,.word "continue",.semi] t
  let t ← take [.word "var",.word "prop",.eq,.word "proto",.lb,.word "name",.rb,.semi] t
  take [.rc,.rc] (← invoke "checkMethod" [.word "prop"] (← functionTest "prop" t))

def parse (ts : Tokens) : Option Program := do
  let (p,t) ← probe ts
  let t ← invoke "checkMethod" [.word "Function",.dot,.word "prototype"] (← survey t)
  let t ← invoke "checkMethods" [.word "JSON"] t
  let t ← invoke "checkMethods" [.word "Math"] t
  let t ← invoke "checkMethods" [.word "Proxy"] t
  let t ← header "builtin_ctors" (← ctors t)
  let ref := [Lexeme.word "builtin_ctors",.lb,.word "i",.rb]
  let t ← invoke "checkMethods" ref t
  let t ← invoke "checkMethods" (ref ++ [.dot,.word "prototype"]) t
  let t ← header "builtin_funcs" (← funcs (← take [.rc] t))
  let t ← invoke "checkMethod" [.word "builtin_funcs",.lb,.word "i",.rb] t
  let [] ← take [.rc] t | none
  return p

end JsProof.Test262.FunctionBuiltinConstruct

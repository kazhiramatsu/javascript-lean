import Test262FunctionNativeSpellingsWitness

/-! The suite exercises precisely two unmodified bound functions and
nine selected built-in function objects. The syntax is shared with the
similar script that also checks capture number two. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNativeSpellings
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Properties (Method Table intrinsicArity standard)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open Values (Number)
open JsProof.Test262.AsyncNative (Receiver Obj stringify)

open FunctionBuiltinPrototype (take)

abbrev scheme := FunctionBuiltinPrototype.scheme
abbrev piece := FunctionBuiltinPrototype.piece
abbrev plain := FunctionBuiltinPrototype.plain
abbrev lexAll := FunctionBuiltinPrototype.lexAll

theorem lexed {s ts} (spelling : plain s = true) (ok : SmScanner.lex scheme s = .ok ts) :
    lexAll s = .ok ts := FunctionBuiltinPrototype.lexed spelling ok

def inspectDescriptor (holder label edge : String) : List Lexeme :=
  [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,.word holder,.dot,
    .word "prototype",.comma,.str (ascii label),.rp,.dot,.word edge]

def Target.syntaxPart : Target → List Lexeme
  | .anonymous => [.word "function",.lp,.rp,.lc,.rc,.dot,.word "bind",.lp,.rp]
  | .named => [.word "function",.word "fn",.lp,.rp,.lc,.rc,.dot,.word "bind",.lp,.rp]
  | .array => [.word "Array"]
  | .objectText => [.word "Object",.dot,.word "prototype",.dot,.word "toString"]
  | .decode => [.word "decodeURI"]
  | .sine => [.word "Math",.dot,.word "asin"]
  | .blink => [.word "String",.dot,.word "prototype",.dot,.word "blink"]
  | .split => [.word "RegExp",.dot,.word "prototype",.lb,.word "Symbol",.dot,.word "split",.rb]
  | .flags => inspectDescriptor "RegExp" "flags" "get"
  | .readProto => inspectDescriptor "Object" "__proto__" "get"
  | .writeProto => inspectDescriptor "Object" "__proto__" "set"

def invoke (label : String) (t : Target) :=
  take ([.word label,.lp] ++ t.syntaxPart)

def calls : List Target → Tokens → Option Tokens
  | [],ts => some ts
  | t::ts,xs => do
    let rest ← invoke "assertNativeFunction" t xs
    calls ts (← take [.rp,.semi] rest)

abbrev Program := List Target

def parse (ts : Tokens) : Option Program := do
  let [] ← calls targets ts | none
  return targets

theorem parses {ts p} (read : parse ts = some p) : p = targets := by
  unfold parse at read
  obtain ⟨xs,_,endOfInput⟩ := Assign.bind_some_iff.mp read
  cases xs with
  | nil => exact (Option.some.inj endOfInput).symm
  | cons => cases endOfInput

end JsProof.Test262.FunctionNativeSpellings

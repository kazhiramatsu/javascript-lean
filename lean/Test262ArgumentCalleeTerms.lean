import Test262ArgumentCalleeChecks

/-! Only an unescaped use-strict string may serve as a directive. Return has its own restricted-production check before token locations are dropped. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentCallee
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionSurface (read has own call)
open ArgumentScripts (calleeKey)
open PrototypeGlobals (thrower root parent)
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open JsProof.Test262.Runtime (Tokens)

def lexAll (s : String) : JsProof.Result Tokens := do
  if (bytes s).any (fun c => decide (c.toNat = 92)) then
    JsProof.reject "argumentCallee" "escaped string outside the profile"
  else BoundInvocation.lexAll s

def declaration (name : String) (strict : Bool) (ts : Input) : Option Input := do
  let body ← consume [.word "function",.word name,.lp,.rp,.lc] ts
  let tail ← consume (if strict then [.str (ascii "use strict"),.semi] else []) body
  consume [.word "return",.word "arguments",.semi,.rc] tail

def same : Input := [.word "assert",.dot,.word "sameValue",.lp]

def desc (x : String) : Input :=
  [.word "var",.word x,.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp]

def absent : Reader Bool
  | .word "undefined"::.rp::.semi::rest => some (true,rest)
  | .word "null"::.rp::.semi::rest => some (false,rest)
  | _ => none

def error : Reader Bool
  | .word "TypeError"::.comma::rest => some (true,rest)
  | .word "RangeError"::.comma::rest => some (false,rest)
  | _ => none

def returned : Reader Fn
  | .word "baz"::.rp::.semi::rest => some (.sloppy,rest)
  | .word "bar"::.rp::.semi::rest => some (.strictOne,rest)
  | _ => none

def contains (s : String) (ts : Input) : Option (Bool × Input) := do
  let .word b::.rp::.semi::rest ← consume (same ++ [.str (ascii s),.word "in",
    .word "argsCallee",.comma]) ts | none
  return (← PrototypeGuards.bool b,rest)

def compare (s : String) := same ++ [.word "argsCallee",.dot,.word s,.comma,
  .word "canonicalTTE",.rp,.semi]

end JsProof.Test262.ArgumentCallee

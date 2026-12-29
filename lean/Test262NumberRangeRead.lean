import Test262NumberRangeTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.NumberRange
open JsProof.Test262.Runtime (Tokens)
open NumberSurface (Constant constant)
open PrototypeGuards (consume bool)
open PrototypeGlobals (finish)
open Assignments (ascii)
open BoundInvocation (Input)

def properties (k : Constant) (ts : Input) : Option Tail := do
  let .word w :: .comma :: .word "enumerable" :: .colon :: .word e :: .comma ::
      .word "configurable" :: .colon :: .word c :: rest ← consume [.word "verifyProperty",
      .lp,.word k.owner,.comma,.str (ascii k.name),.comma,.lc,.word "writable",.colon] ts | none
  match rest with
  | [.rc,.rp,.semi] | [.comma,.rc,.rp,.semi] =>
    return .properties (← bool w) (← bool e) (← bool c)
  | _ => none

def arithmetic (ts : Input) : Option Program := do
  let .word owner :: .dot :: .word name :: .comma :: .str ty :: rest ←
    consume [.word "typeof"] ts | none
  let k ← constant owner (ascii name)
  let ((a,b),endpoints) ← bounds k (← finish rest)
  let (d,.comma :: tail) ← bound (← consume [.word "assert",.dot,.word "sameValue",.lp,
    .word k.owner,.dot,.word k.name,.word "/"] endpoints) | none
  let (answer,ending) ← bound tail
  let [] ← finish ending | none
  return ⟨k,a,b,.division ty d answer⟩

def decode (ts : Input) : Option Program := do
  match ts with
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: rest => arithmetic rest
  | .word "assert" :: .lp :: .word owner :: .dot :: .word name :: _ =>
    let k ← constant owner (ascii name)
    let ((a,b),rest) ← bounds k ts
    return ⟨k,a,b,← properties k rest⟩
  | _ => none

def parse (ts : Tokens) := decode (separated ts)

end JsProof.Test262.NumberRange

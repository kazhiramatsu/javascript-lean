import Test262PrototypeGuardsTerms
import Test262GlobalConstructorRun

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.GlobalConstructor
open BoundInvocation (Reader)
open JsProof.Test262.Runtime (Tokens)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)

abbrev lexAll := BoundInvocation.lexAll

def lines : Tokens → Bool
  | [] => true
  | ⟨.arrow,true⟩ :: _ => false
  | _ :: rest => lines rest

def inputs : Reader Input
  | .rp :: rest => some (.none,rest)
  | .lb :: .rb :: .rp :: rest => some (.array,rest)
  | .str [] :: .rp :: rest => some (.text,rest)
  | .number n :: .rp :: rest => do
    guard (n ≤ 9007199254740991)
    return (.decimal n,rest)
  | _ => none

def attempt (name : String) (ts : BoundInvocation.Input) : Option (Input × Bool) := do
  let wrapped := consume [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .lp,.rp,.arrow,.lc] ts
  let start ← consume [.word "new",.word name,.lp] (wrapped.getD ts)
  let (args,.semi :: tail) ← inputs start | none
  match wrapped,tail with
  | none,[] => return (args,false)
  | some _,.rc :: rest =>
    let [] ← finish rest | none
    return (args,true)
  | _,_ => none

def decode : BoundInvocation.Input → Option Program
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "isConstructor" ::
    .lp :: .word name :: .rp :: .comma :: .word expected :: rest => do
    let k ← lookup name
    let b ← PrototypeGuards.bool expected
    let (args,wrapped) ← attempt name (← finish rest)
    guard (supported k args)
    return ⟨name,b,args,wrapped⟩
  | _ => none

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    lines ts = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.GlobalConstructor

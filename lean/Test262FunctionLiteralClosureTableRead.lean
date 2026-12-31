import Test262FunctionLiteralClosureCaptureRead

/-! Read an ordered sequence of distinct p-prefixed decimal keys. Only the final m field can hold a function. This grammar precludes __proto__, symbol overrides and custom primitive conversions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionLiteralClosure
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionReturn (Env Frame enter)
open Values (Number)
open FunctionHeritage (take tight startOf assertion)

def numbered (id : String) :=
  match bytes id with
  | 'p'::c::cs => digit c && cs.all digit
  | _ => false

def members : Nat → List String → Tokens → Option (Fields × Tokens)
  | fuel+1,seen,⟨.word id,_⟩::⟨.colon,_⟩::⟨.number n,_⟩::⟨.comma,_⟩::ts => do
    guard (numbered id && !seen.contains id)
    let (fs,t) ← members fuel (id::seen) ts
    return ((id,n)::fs,t)
  | _,_,ts => some ([],ts)

def addition (name : String) (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.str s,_⟩::t ← take [.word name,.addEq] ts | none
  return (s,← take [.semi] t)

def table (ts : Tokens) : Option Program := do
  let ⟨.number localValue,_⟩::t ← take [.word "function",.word "f",.lp,.rp,.lc,
    .word "var",.word "proto",.eq,.lc,.word "p8",.colon] ts | none
  let (fields,t) ← members 32 [] (← take [.rc,.semi,.word "var",.word "obj",.eq,.lc] t)
  let t ← take [.word "m",.colon,.word "function",.lp,.rp,.lc] t
  let ⟨.number result,_⟩::t ← returning t | none
  let t ← returning (← take [.semi,.rc,.rc,.semi] t)
  let t ← take [.word "obj",.semi,.rc,.word "var",.word "expect",.eq,.word "f",.lp,.rp,
    .comma,.word "actual",.eq,.word "f",.lp,.rp,.semi] t
  let (l,t) ← addition "expect" t
  let (r,t) ← addition "actual" t
  assertion t
  return .literal ⟨localValue,fields,result,l,r⟩

end JsProof.Test262.FunctionLiteralClosure

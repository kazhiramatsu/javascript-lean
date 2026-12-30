import Test262SpeciesIdentityRun

/-! The direct and helper forms share an assertion grammar. All
references in the body must resolve to the intended bindings. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.SpeciesIdentity
open Objects
open Values (Text)
open SpeciesMeta (Family Site World initial root base fnProto sees seen refers Knows known knows)
open PrimitiveHome (key)
open IntrinsicOwn (Reads)
open Symbols (Constant)
open TopLevel (Env)
open TypedArrayBrands (Reader Tokens)
open SpeciesMeta (target family safe)

def distinct : List String → Bool
  | [] => true
  | x :: xs => safe x && !xs.contains x && distinct xs

def helperBody (d : Names) : Reader Names
  | .word "Object" :: .dot :: .word "getOwnPropertyDescriptor" :: .lp :: .word arg ::
      .comma :: .word "Symbol" :: .dot :: .word "species" :: .rp :: .dot :: .word "get" ::
      .semi :: .word "return" :: .word x :: .logical .andOp :: .word y :: .dot ::
      .word "name" :: .semi :: .rc :: rest => do
    guard (arg == d.owner && x == d.localId && y == d.localId)
    return (d,rest)
  | _ => none

def declaration : Reader Names
  | .word "function" :: .word name :: .lp :: .word arg :: .comma :: .word ignored ::
      .rp :: .lc :: .word "var" :: .word tmp :: .gt :: rest => do
    guard (distinct [name,arg,ignored,tmp])
    helperBody ⟨name,arg,ignored,tmp⟩ rest
  | _ => none

def expression : Option Names → Reader Site
  | none,ts => do
    let (s,.dot :: .word "get" :: .dot :: .word "name" :: rest) ← target ts | none
    return (s,rest)
  | some n,.word callee :: .lp :: .word ctor :: .comma :: .word "Symbol" :: .dot ::
      .word "species" :: .rp :: rest => do
    guard (callee == n.name)
    return (.species (← family ctor),rest)
  | _,_ => none

def assertions (d : Option Names) : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | n+1,.word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (s,.comma :: .text name :: .rp :: .semi :: rest) ← expression d ts | none
    return ⟨s,name⟩ :: (← assertions d n rest)
  | _,_ => none

end JsProof.Test262.SpeciesIdentity

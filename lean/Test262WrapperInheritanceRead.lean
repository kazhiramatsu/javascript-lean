import Test262WrapperInheritanceTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.WrapperInheritance
open BoundInvocation (Input)
open JsProof.Test262.Runtime (Tokens)
open PrototypeGuards (consume bool)
open PrototypeGlobals (finish)

def own (holder : String) (ts : Input) : Option Program := do
  let w ← wrapper holder
  let .str k :: .rp :: .comma :: .word yes :: more ← consume
    [.word "prototype",.dot,.word "hasOwnProperty",.lp] ts | none
  guard ((home w).own (.string k)).isSome
  let [] ← finish more | none
  return ⟨w,.property k (← bool yes)⟩

def same : Input → Option Program
  | .lp :: .word "new" :: .word holder :: .lp :: ts => freshPair holder ts
  | .word "Object" :: ts => directScript ts
  | .word holder :: .dot :: ts => own holder ts
  | _ => none

def ancestor (holder : String) (ts : Input) : Option Program := do
  let .word name :: rest ← consume [.word "prototype",.dot,.word "isPrototypeOf",.lp] ts | none
  let w ← wrapper name
  match holder,rest with
  | "Object", .dot :: .word "prototype" :: .rp :: tail =>
    let [] ← finish tail | none
    return ⟨w,.objectParent⟩
  | "Function", .rp :: tail =>
    let [] ← finish tail | none
    return ⟨w,.functionParent⟩
  | _,_ => none

def assertion : Input → Option Program
  | .word holder :: .dot :: .word "hasOwnProperty" :: .lp :: .str name :: .rp :: ts =>
    constructorKey holder name ts
  | .word holder :: .dot :: ts => ancestor holder ts
  | _ => none

def decode : Input → Option Program
  | .word "assert" :: .lp :: ts => assertion ts
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => same ts
  | _ => none

def parse (ts : Tokens) := decode (ts.map Runtime.Token.lexeme)

end JsProof.Test262.WrapperInheritance

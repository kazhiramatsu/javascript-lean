import Test262WrapperTagTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.WrapperTag
open BoundInvocation (Input)
open JsProof.Test262.Runtime (Tokens)
open WrapperInheritance (wrapper argument)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)

def invoke (proto : String) (ts : Input) : Option Program := do
  let .word name :: .lp :: args ← consume [.eq,.word "Object",.dot,.word "getPrototypeOf",
    .lp,.word "new"] ts | none
  let (n,.rp :: .semi :: .word "var" :: .word id :: .eq :: body) ← argument args | none
  guard (NumberSurface.localName proto && NumberSurface.localName id && proto != id)
  let .str tag :: tail ← consume [.word "Object",.dot,.word "prototype",.dot,.word "toString",
    .dot,.word "call",.lp,.word proto,.rp,.semi,.word "assert",.dot,.word "sameValue",
    .lp,.word id,.comma] body | none
  let [] ← finish tail | none
  return ⟨← wrapper name,.call n tag⟩

def decode (ts : Input) : Option Program := do
  match ts with
  | .word "delete" :: .word name :: rest => inherited name rest
  | .word "var" :: .word id :: rest => invoke id rest
  | .word "assert" :: .lp :: .word name :: _ =>
    let (x,[]) ← comparison name ts | none
    return ⟨← wrapper name,.comparison x⟩
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "typeof" :: .word name ::
      .dot :: .word "prototype" :: .comma :: .str ty :: rest => prototype name ty rest
  | _ => none

def parse (ts : Tokens) := decode (ts.map Runtime.Token.lexeme)

end JsProof.Test262.WrapperTag

import Test262ClassPrivateClosedSyntax

/-!
The expected exception is already contradicted by the second field
construction. Subsequent declarations must nevertheless parse before
Script evaluation starts. This grammar checks them all, including each
private name and every line-sensitive return.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateClosed
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)

namespace Read
open ProtoRealm.Read (take)
open ProxyOrigin.Read (sameLine)
open ClassDefault.Read (natural)
def text : Tokens → Option (Text × Tokens)
  | ⟨.str s,_⟩::t => some (s,t)
  | _ => none

def remaining (s : Style) (getter : Bool) (t : Tokens) : Option (Trial × Tokens) := do
  let label := if getter then "privateAccessor" else "privateMethod"
  let cls := if getter then "ClassWithPrivateAccessor" else "ClassWithPrivateMethod"
  let access := if getter then [Lexeme.word "publicAccessor"]
    else [.word "publicMethod",.lp,.rp]
  let t ← ctor s (← beginClass s cls t)
  let t ← take [.rc] t
  let t ← take (if getter then [.word "get"] else []) t
  let t ← take [.word "#",.word label,.lp,.rp,.lc,.word "return"] t
  sameLine t
  let (v,t) ← natural t
  let head := if getter then .word "get" :: access ++ [.lp,.rp] else access
  let t ← publicHead s head (← take [.semi,.rc,.semi] t)
  let t ← take [.word label] t
  let t ← take (if getter then [] else [.lp,.rp]) t
  let (expected,t) ← exercise s cls (if getter then "a" else "m") access
    (← take [.semi,.rc,.rc] t)
  return (⟨v,expected⟩,t)

def standalone (static_ : Bool) (t : Tokens) : Option (Text × Tokens) := do
  let cls := if static_ then "TestNonExtensibleStaticData" else "TestNonExtensibleData"
  let t ← if static_ then caught t else some t
  let t ← take [.word "class",.word cls,.lc] t
  let t ← take (if static_ then [.word "static"] else []) t
  let t ← prevention (← take [.word "#",.word "g",.eq,.lp] t)
  let receiver := if static_ then cls else "this"
  let (lit,t) ← text (← take [.word receiver,.rp,.comma] t)
  let t ← take [.rp,.semi,.rc] t
  let t ← if static_ then some t else do
    take [.word "new",.word cls,.lp,.rp,.semi] (← caught t)
  return (lit,← take [.rc,.rp,.semi] t)

def tail (s : Style) (t : Tokens) : Option Remainder := do
  if t.isEmpty then return .done
  let (method,t) ← remaining s false t
  let (accessor,t) ← remaining s true t
  match s with
  | .returned =>
    guard t.isEmpty
    return .members method accessor none
  | .inherited =>
    let (one,t) ← standalone false t
    let (two,[]) ← standalone true t | none
    return .members method accessor (some (one,two))
end Read

def parse (t : Tokens) : Option Program := do
  let (s,t) ← Read.classBase t
  let (v,t) ← Read.first s t
  let (expected,t) ← Read.exercise s "ClassWithPrivateField" "t" [.word "val",.lp,.rp] t
  return ⟨s,⟨v,expected⟩,← Read.tail s t⟩
end JsProof.Test262.ClassPrivateClosed

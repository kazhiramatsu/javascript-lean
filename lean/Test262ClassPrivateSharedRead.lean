import Test262ClassPrivateSharedSyntax

/-!
Read all helper, constructor and caller assertions. The two new
expressions create distinct instances. The outer calls read c.ref
before invoking the returned function with c as the receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateShared
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open ClassPrivateMembers (observe Observed observe_iff)
open FunctionMetadata (ascii)
open CompoundPrivate (applyCode)

namespace Read
open ProtoRealm.Read (take)
open ProxyOrigin.Read (sameLine)
open ClassDefault.Read (same)
open ObjectBox.Read (assertionEnd)

def observation (kind : Kind) (inside : Bool) (t : Tokens) : Option (Observation × Tokens) := do
  let fn := if inside then self else ref
  let title := fn ++ [.dot,.word "name"]
  match kind with
  | .fields =>
    let object := if inside then "this" else "c"
    let (value,t) ← assertion (part object ++ [.word "a"]) t
    let b := if inside then [.word "#",.word "b"] else [.word "bGetter"]
    let (hidden,t) ← assertion (part object ++ b) t
    return (.fields value hidden,t)
  | .ordinary =>
    let (value,t) ← assertion (fn ++ [.lp,.rp]) t
    let (name,t) ← assertion title t
    return (.ordinary value name,t)
  | .generator =>
    let t ← take ([.word "var",.word "res",.eq] ++ fn ++
      [.lp,.rp,.dot,.word "next",.lp,.rp,.semi]) t
    let (value,t) ← assertion (part "res" ++ [.word "value"]) t
    let (done,t) ← assertion (part "res" ++ [.word "done"]) t
    let (name,t) ← assertion title t
    return (.generator value done name,t)

def constructorBody (kind : Kind) (t : Tokens) : Option (Bool × Datum × Observation × Tokens) := do
  let t ← take [.word "constructor",.lp,.rp,.lc] t
  let (ownThis,t) ← has [.word "this"] t
  let (typeName,t) ← assertion ([.word "typeof"] ++ self) t
  let t ← assertionEnd (← take ([.word "this",.dot,.word "ref",.comma] ++ self) (← same t))
  let t ← take (self ++ [.comma,.lp,.lp,.rp]) (← same t)
  sameLine t
  let t ← assertionEnd (← take [.arrow,.word "this",.rp,.lp,.rp,.dot,.word "#",.word "m"] t)
  let (inside,t) ← observation kind true t
  return (ownThis,typeName,inside,← take [.rc] t)

def instanceCall (binding : String) :=
  take [.word "var",.word binding,.eq,.word "new",.word "C",.lp,.rp,.semi]

def repeated (t : Tokens) : Option Program := do
  let (expression,t) ← ClassPrivateMembers.Read.start (← helper t)
  let (kind,d,t) ← elements t
  let (ownThis,typeName,inside,t) ← constructorBody kind t
  let t ← ClassPrivateMembers.Read.finish expression t
  let t ← instanceCall "other" (← instanceCall "c" t)
  let (ownProto,t) ← has [.word "C",.dot,.word "prototype"] t
  let (ownClass,t) ← has [.word "C"] t
  let (ownFirst,t) ← has [.word "c"] t
  let t ← assertionEnd (← take (ref ++ [.comma,.word "other",.dot,.word "ref"]) (← same t))
  let (outside,[]) ← observation kind false t | none
  return ⟨expression,.two ⟨kind,d,ownThis,typeName,inside,ownProto,ownClass,ownFirst,outside⟩⟩
end Read

def parse (t : Tokens) : Option Program := Read.title t <|> Read.repeated t
end JsProof.Test262.ClassPrivateShared

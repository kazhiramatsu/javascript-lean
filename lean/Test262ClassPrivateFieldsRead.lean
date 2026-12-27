import Test262ClassPrivateFieldsSyntax

/-!
The literal initializer, computed name, receiver expression and member
order are read separately. A private identifier appearing before its
declaration must still resolve to a declaration in the same class.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateFields
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open ClassPrivateMembers (Assertion Observed observe Verified)
open CompoundPrivate (applyCode)

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine)
open ClassDefault.Read (natural same)
open ObjectBox.Read (assertionEnd)
open ClassPrivateMembers.Read (literal expected fixed assertions returned caller)

def ratio (t : Tokens) : Option Program := do
  let (expression,t) ← ClassPrivateMembers.Read.start t
  let (initial,t) ← field "m" t
  let t ← fixed (← take [.lb] t)
  let (k,t) ← natural (← take [.rb,.eq,.word "this",.dot,.word "#",.word "m",.word "/"] t)
  let t ← take [.semi,.word "checkPrivateField",.lp,.rp,.lc] t
  let (checks,t) ← assertions 14 t
  guard (!checks.isEmpty)
  let (d,t) ← expected (← take [.word "this",.dot,.word "#",.word "m"] (← same t))
  let (ret,t) ← returned t
  let result ← caller "checkPrivateField" (← ClassPrivateMembers.Read.finish expression t)
  return .ratio ⟨expression,initial,k,checks,d,ret,result⟩

def element (t : Tokens) : Option (Element × Tokens) := do
  if let some (d,t) := field "f" t then return (.privateField d,t)
  let getter := take [.word "get"] t
  let label := if getter.isSome then "f" else "m"
  let t ← take [.word "#",.word label,.lp,.rp,.lc,.word "throw"] (getter.getD t)
  sameLine t
  return (if getter.isSome then .getter else .method,
    ← take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc] t)

def computed (global : Bool) (t : Tokens) : Option (String × Bool × Datum × Tokens) := do
  let obj := if global then "self" else "this"
  let (label,t) ← word (← take [.lb,.word obj,.dot,.word "#"] t)
  let call := take [.lp,.rp] t
  let (d,t) ← literal (← take [.rb,.eq] (call.getD t))
  return (label,call.isSome,d,← take [.semi] t)

def early (t : Tokens) : Option Program := do
  let outer := take [.word "const",.word "self",.eq,.word "this",.semi] t
  let t ← take [.word "class",.word "C",.lc] (← throws (outer.getD t))
  let first := element t
  let (label,call,d,t) ← computed outer.isSome ((first.map Prod.snd).getD t)
  let (member,t) ← match first with
    | some (member,_) => some (member,t)
    | none => element t
  guard (decide (member.label = label))
  guard (decide (call = (match member with | .method => true | _ => false)))
  let [] ← assertionEnd (← take [.rc,.rc] t) | none
  return .early ⟨outer.isSome,first.isSome,member,d⟩
end Read

def parse (t : Tokens) : Option Program :=
  Read.chain t <|> Read.ratio t <|> Read.early t
end JsProof.Test262.ClassPrivateFields

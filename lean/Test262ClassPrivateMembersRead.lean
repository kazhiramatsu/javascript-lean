import Test262ClassPrivateMembersSyntax

/-!
A statement declaration may be followed by a same-line statement.
An expression assigned with var needs a semicolon or a preceding
line terminator before the subsequent lexical declaration.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassPrivateMembers
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Memory Address Slot)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Legacy (Side)

namespace Read
open ProtoRealm.Read (take)
open ClassDefault.Read (same)

def exercise (m : Member) (t : Tokens) : Option (Option Datum × Datum × Tokens) := do
  let base := [Lexeme.word "this",.dot,.word "#",.word "m"]
  match m with
  | .setter =>
    let (argument,t) ← literal (← take (base ++ [.eq]) t)
    let t ← same (← take [.semi] t)
    let (d,t) ← expected (← take [.word "this",.dot,.word "_v"] t)
    return (some argument,d,t)
  | .getter _ =>
    let (d,t) ← expected (← take base (← same t))
    return (none,d,t)
  | .method _ =>
    let (d,t) ← expected (← take (base ++ [.lp,.rp]) (← same t))
    return (none,d,t)

def finish (expression : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.rc] t
  if let some t := take [.semi] t then return t
  guard (!expression || t.head?.any Runtime.Token.line)
  return t

def caller (fn : String) (t : Tokens) : Option Datum := do
  let t ← take [.word "let",.word "c",.eq,.word "new",.word "C",.lp,.rp,.semi] t
  let (d,[]) ← expected (← take [.word "c",.dot,.word fn,.lp,.rp] (← same t)) | none
  return d
end Read

def parse (t : Tokens) : Option Program := do
  let (expression,t) ← Read.start t
  let (member,t) ← Read.member t
  let (field,t) ← Read.computed t
  let t ← ProtoRealm.Read.take [.word member.checkName,.lp,.rp,.lc] t
  let (checks,t) ← Read.assertions 14 t
  guard (!checks.isEmpty)
  let (arg,out,t) ← Read.exercise member t
  let (ret,t) ← Read.returned t
  let expected ← Read.caller member.checkName (← Read.finish expression t)
  return ⟨expression,member,field,checks,arg,out,ret,expected⟩
end JsProof.Test262.ClassPrivateMembers

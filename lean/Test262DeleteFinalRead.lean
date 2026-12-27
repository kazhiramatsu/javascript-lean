import Test262DeleteOrdinary
import ObjectDeleteNames
import ObjectIntegrityOrdinary
import Test262ConstructorValues

/-!
Read a strict assignment to a removed key, new RegExp() followed by
a length deletion, and an own-name deletion walk. The walk records the
skipped name and the value retained if the assignment throws.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteFinal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentVariable (global scope Target)
open CompoundAccess (constant)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Deletion.StrictLoop

abbrev Tokens := Runtime.Tokens

inductive Program where
  | prevent (x y next : Nat)
  | constructorLength
  | names (skipped marker : Text)
  deriving Lean.ToExpr, Repr

namespace Read
open ProtoRealm.Read (take)
open ProxyOrigin.Read (sameLine stringKey)

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,c::cs => do
    if let '!'::'='::'='::tail := c::cs then
      return ⟨.word "!==",line⟩ :: (← scan fuel false tail)
    if c == '<' then
      guard (!(cs.head? == some '<' || cs.head? == some '=' || cs.head? == some '!'))
      return ⟨.word "<",line⟩ :: (← scan fuel false cs)
    let (part,tail) ← Runtime.Lex.read false line c cs
    let more ← scan fuel part.after tail
    return part.emit line more

def prevent (t : Tokens) : Option Program := do
  let ⟨.number x,_⟩::t ← take [.word "var",.word "a",.eq,.lc,.word "x",.colon] t | none
  let t ← take [.comma,.word "get",.word "y",.lp,.rp,.lc,.word "return"] t
  sameLine t
  let ⟨.number y,_⟩::t := t | none
  let t ← take [.semi,.rc,.comma,.rc,.semi,.word "delete",.word "a",.dot,.word "x",.semi,
    .word "Object",.dot,.word "preventExtensions",.lp,.word "a",.rp,.semi] t
  let ⟨.number z,_⟩::t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",
    .comma,.word "function",.lp,.rp,.lc,.word "a",.dot,.word "x",.eq] t | none
  let [] ← take [.semi,.rc,.rp,.semi] t | none
  return .prevent x y z

def length (t : Tokens) : Option Program := do
  let [] ← take [.word "var",.word "a",.eq,.word "new",.word "RegExp",.lp,.rp,.semi,
    .word "var",.word "b",.eq,.word "delete",.word "RegExp",.dot,.word "length",.semi] t | none
  return .constructorLength

def failure (suffix : List Lexeme) (t : Tokens) : Option Tokens := do
  let t ← take [.word "throw"] t
  sameLine t
  let (.string _,t) ← stringKey (← take [.word "new",.word "Test262Error",.lp] t) | none
  take (suffix ++ [.rp,.semi,.rc]) t

def walk (t : Tokens) : Option Program := do
  let t ← take [.word "var",.word "reNames",.eq,.word "Object",.dot,.word "getOwnPropertyNames",
    .lp,.word "RegExp",.rp,.semi,.word "for",.lp,.word "var",.word "i",.eq,.number 0,
    .comma,.word "len",.eq,.word "reNames",.dot,.word "length",.semi,.word "i",
    .word "<",.word "len",.semi,.word "i"] t
  sameLine t
  let t ← take [.increment,.rp,.lc,.word "var",.word "reName",.eq,.word "reNames",.lb,
    .word "i",.rb,.semi,.word "if",.lp,.word "reName",.word "!=="] t
  let (.string skip,t) ← stringKey t | none
  let (.string marker,t) ← stringKey (← take [.rp,.lc,.word "var",.word "deleted",.eq] t) | none
  let t ← take [.semi,.word "try",.lc,.word "deleted",.eq,.word "delete",.word "RegExp",
    .lb,.word "reName",.rb,.semi,.rc,.word "catch",.lp,.word "err",.rp,.lc] t
  let t ← failure [.plus,.word "err"] (← take [.word "if",.lp,.bang,.lp,.word "err",
    .word "instanceof",.word "TypeError",.rp,.rp,.lc] t)
  let t ← failure [] (← take [.rc,.word "if",.lp,.word "deleted",.same,.word "false",.rp,.lc] t)
  let [] ← take [.rc,.rc] t | none
  return .names skip marker
end Read

def lexAll (s : String) : Result Tokens :=
  match Read.scan (s.utf8ByteSize+1) false (bytes s) with
  | none => reject "syntax" "unsupported own-name deletion"
  | some ts => .ok ts

def parse (t : Tokens) : Option Program := Read.prevent t <|> Read.length t <|> Read.walk t
end JsProof.Test262.DeleteFinal

import ObjectDeleteSuper
import Test262AssignmentPropertyRealm
import Test262CompoundEnvRealm
import SuperCall

/-!
Read entire assert.throws bodies, including the poisoned key and
constructor bodies. The expected error is independent of the program.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Delete
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Expression Hooks)
open CompoundAccess (constant require_eq)
open CompoundEnv (referenceError referenceMatch)
open AssignmentProperty (Layout declare)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Error where
  | reference
  | type
  deriving Repr, Lean.ToExpr

inductive Case where
  | member (base index : V)
  | missing (first next : Nat)
  | method
  | nullPrototype
  | poisoned (message : Text)
  | unbound (message : Text)
  | bound
  deriving Repr, Lean.ToExpr

structure Program where
  code : Case
  expected : Error
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word)
open ProxyOrigin.Read (sameLine stringKey)
open ObjectBox.Read (literal)

def start (t : Tokens) : Option (Error × Tokens) := do
  let (name,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] t)
  let error ← match name with
    | "TypeError" => some Error.type
    | "ReferenceError" => some Error.reference
    | _ => none
  return (error,← take [.comma] t)

def arrow (t : Tokens) : Option (Error × Tokens) := do
  let (expected,t) ← start t
  let t ← take [.lp,.rp] t
  sameLine t
  return (expected,← take [.arrow] t)

def finish (code : Case) (body : List Lexeme) (t : Tokens) : Option Program := do
  let (expected,t) ← arrow t
  let [] ← take (body ++ [.rp,.semi]) t | none
  return ⟨code,expected⟩

def member (t : Tokens) : Option Program := do
  let (base,t) ← literal (← take [.word "var",.word "base",.eq] t)
  guard (decide (base = .undef) || decide (base = .primitive .null))
  let (expected,t) ← start (← take [.semi] t)
  let t ← take [.word "function",.lp,.rp,.lc,.word "delete",.word "base"] t
  let (index,t) ← if let some t := take [.dot,.word "prop"] t then pure (str "prop",t)
    else do
      let (v,t) ← literal (← take [.lb] t)
      pure (v,← take [.rb] t)
  let [] ← take [.semi,.rc,.rp,.semi] t | none
  return ⟨.member base index,expected⟩

def missing (t : Tokens) : Option Program := do
  let (expected,t) ← arrow t
  let ⟨.number i,_⟩::t ← take [.lc,.word "delete",.word "Object",.lb] t | none
  let ⟨.number j,_⟩::t ← take [.rb,.lb] t | none
  guard (i ≤ 4294967294 && j ≤ 4294967294)
  let [] ← take [.rb,.semi,.rc,.rp,.semi] t | none
  return ⟨.missing i j,expected⟩

def method (t : Tokens) : Option Program := do
  let t ← take [.word "class",.word "X",.lc,.word "method",.lp,.rp,.lc,.word "return"] t
  sameLine t
  let t ← take [.word "this",.semi,.rc,.rc,.word "class",.word "Y",.word "extends",.word "X",
    .lc,.word "method",.lp,.rp,.lc,.word "delete",.word "super",.dot,.word "method",.semi,
    .rc,.rc,.word "const",.word "y",.eq,.word "new",.word "Y",.lp,.rp,.semi] t
  finish .method [.lc,.word "y",.dot,.word "method",.lp,.rp,.semi,.rc] t

def nullPrototype (t : Tokens) : Option Program := do
  let t ← take [.word "class",.word "C",.lc,.word "static",.word "m",.lp,.rp,.lc,.word "delete",
    .word "super",.dot,.word "x",.semi,.rc,.rc,.word "Object",.dot,.word "setPrototypeOf",.lp,
    .word "C",.comma,.word "null",.rp,.semi] t
  finish .nullPrototype [.lc,.word "C",.dot,.word "m",.lp,.rp,.semi,.rc] t

def failure (t : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "throw"] t
  sameLine t
  let (.string msg,t) ← stringKey (← take [.word "new",.word "Test262Error",.lp] t) | none
  return (msg,← take [.rp,.semi,.rc] t)

def poisoned (t : Tokens) : Option Program := do
  let (msg,t) ← failure (← take [.word "var",.word "key",.eq,.lc,.word "toString",.lp,.rp,.lc] t)
  let t ← take [.rc,.semi,.word "var",.word "obj",.eq,.lc,.word "m",.lp,.rp,.lc,.word "delete",
    .word "super",.lb,.word "key",.rb,.semi,.rc,.rc,.semi] t
  finish (.poisoned msg) [.word "obj",.dot,.word "m",.lp,.rp] t

def unbound (t : Tokens) : Option Program := do
  let (msg,t) ← failure (← take [.word "class",.word "Base",.lc,.word "constructor",.lp,.rp,.lc] t)
  let t ← take [.rc,.word "class",.word "Derived",.word "extends",.word "Base",.lc,
    .word "constructor",.lp,.rp,.lc,.word "delete",.word "super",.lb,.lp,.word "super",
    .lp,.rp,.comma,.number 0,.rp,.rb,.semi,.rc,.rc] t
  finish (.unbound msg) [.word "new",.word "Derived"] t

def bound (t : Tokens) : Option Program := do
  let t ← take [.word "class",.word "C",.word "extends",.word "Object",.lc,.word "constructor",
    .lp,.rp,.lc,.word "super",.lp,.rp,.semi,.word "delete",.word "super",.dot,.word "x",.semi,
    .rc,.rc] t
  finish .bound [.lc,.word "new",.word "C",.lp,.rp,.semi,.rc] t
end Read

def parse (t : Tokens) : Option Program :=
  Read.member t <|> Read.missing t <|> Read.method t <|> Read.nullPrototype t <|>
    Read.poisoned t <|> Read.unbound t <|> Read.bound t
end JsProof.Test262.Delete

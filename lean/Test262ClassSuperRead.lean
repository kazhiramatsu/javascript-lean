import Test262ClassDefault
import Test262SuperMethodGet
import ObjectAssignmentProperty

/-!
Read class super references in methods, accessors and constructors.
All input literals and comparisons are independent and every statement
must be consumed. Return, throw and postfix forms check line breaks.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassSuper
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Objects.Compound.Property (Expression Hooks)
open SuperMethod (Scope Name)
open JsProof.Test262.Runtime (Lexeme)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Member where
  | method | getter
  | setter (supplied argument expectedMethod : Nat)
  deriving Repr, Lean.ToExpr

def prop (isStatic : Bool) := if isStatic then "x" else "y"

def Member.field (isStatic : Bool) : Member → String
  | .method => "method"
  | _ => prop isStatic

structure Trial where
  isStatic : Bool
  parentMethod : Nat
  parentGetter : Nat
  child : Member
  expectedGetter : Nat
  observed : Nat
  deriving Repr, Lean.ToExpr

structure Constructor where
  start : Nat
  field : Nat
  seen : Nat
  count : Nat
  deriving Repr, Lean.ToExpr

inductive Program where
  | early (expected : SuperErrors.Expected)
  | after (body : Constructor)
  | member (trial : Trial)
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word)
open ProxyOrigin.Read (sameLine)
open ObjectBox.Read (assertionEnd)
open ClassDefault.Read (natural same postfixIncrement)

def expected (t : Tokens) : Option (Nat × Tokens) := do
  let (value,t) ← natural (← take [.comma] t)
  return (value,← assertionEnd t)

def classC := take [.word "class",.word "C",.word "extends",.word "B",.lc]

def getterTest (t : Tokens) : Option (Nat × Tokens) := do
  expected (← take [.word "super",.dot,.word "x"] (← same t))

def early (t : Tokens) : Option Program := do
  let t ← take [.word "class",.word "Derived",.word "extends",.word "Object",.lc,
    .word "constructor",.lp,.rp,.lc,.word "super",.lb,.word "super",.lp,.rp,.rb,.semi,
    .word "throw"] t
  sameLine t
  let (error,t) ← word (← take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc,.rc,
    .word "assert",.dot,.word "throws",.lp] t)
  let [] ← assertionEnd (← take [.comma,.word "function",.lp,.rp,.lc,.word "new",
    .word "Derived",.lp,.rp,.semi,.rc] t) | none
  match error with
  | "ReferenceError" => return .early .reference
  | "TypeError" => return .early .type
  | _ => none

def after (t : Tokens) : Option Program := do
  let (start,t) ← natural (← take [.word "var",.word "calls",.eq] t)
  let (field,t) ← natural (← take [.semi,.word "class",.word "B",.lc,.rc,.word "B",.dot,
    .word "prototype",.dot,.word "x",.eq] t)
  let t ← classC (← take [.semi] t)
  let t ← take [.word "constructor",.lp,.rp,.lc,.word "super",.lp,.rp,.semi] t
  let (seen,t) ← getterTest (← postfixIncrement "calls" t)
  let t ← same (← take [.rc,.rc,.word "new",.word "C",.semi] t)
  let (count,[]) ← expected (← take [.word "calls"] t) | none
  return .after ⟨start,field,seen,count⟩

def staticTokens (stat : Bool) : List Lexeme := if stat then [.word "static"] else []

def parentPart (stat getter : Bool) (t : Tokens) : Option (Nat × Tokens) := do
  let tokens : List Lexeme := if getter then [.word "get",.word "x"] else [.word "method"]
  let t ← take (staticTokens stat ++ tokens ++ [.lp,.rp,.lc,.word "return"]) t
  sameLine t
  let (n,t) ← natural t
  return (n,← take [.semi,.rc] t)

def parent (stat : Bool) (t : Tokens) : Option (Nat × Nat × Tokens) := do
  let (m,t) ← parentPart stat false (← take [.word "class",.word "B",.lc] t)
  let (g,t) ← parentPart stat true t
  let t ← classC (← take [.rc] t)
  return (m,g,← take (staticTokens stat) t)

def invoke := take [.word "super",.dot,.word "method",.lp,.rp]
def use (stat : Bool) (t : Tokens) : Option Tokens := do
  let recv : List Lexeme := if stat then [.word "C"] else [.word "new",.word "C",.lp,.rp]
  take (recv ++ [.dot]) (← same t)

def member (stat getter : Bool) (t : Tokens) : Option Program := do
  let (m,g,t) ← parent stat t
  let k : List Lexeme := if getter then [.word "get",.word (prop stat)] else [.word "method"]
  let (want,t) ← getterTest (← take (k ++ [.lp,.rp,.lc]) t)
  let t ← take [.word "return"] t
  sameLine t
  let t ← use stat (← take [.semi,.rc,.rc] (← invoke t))
  let requested := if getter then [Lexeme.word (prop stat)] else [.word "method",.lp,.rp]
  let (observed,[]) ← expected (← take requested t) | none
  return .member ⟨stat,m,g,if getter then .getter else .method,want,observed⟩

def setter (stat : Bool) (t : Tokens) : Option Program := do
  let (m,g,t) ← parent stat t
  let t ← take [.word "set",.word (prop stat),.lp,.word "v",.rp,.lc] t
  let (arg,t) ← expected (← take [.word "v"] (← same t))
  let (want,t) ← getterTest t
  let (method,t) ← expected (← invoke (← same t))
  let t ← use stat (← take [.rc,.rc] t)
  let (rhs,t) ← natural (← take [.word (prop stat),.eq] t)
  let (observed,[]) ← expected t | none
  return .member ⟨stat,m,g,.setter rhs arg method,want,observed⟩

def trial (stat : Bool) (t : Tokens) := member stat false t <|> member stat true t <|> setter stat t
end Read

def parse (t : Tokens) := Read.early t <|> Read.after t <|> Read.trial false t <|> Read.trial true t
end JsProof.Test262.ClassSuper

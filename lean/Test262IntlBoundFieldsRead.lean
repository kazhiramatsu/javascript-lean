import Test262IntlBound
import Test262IntlConstruction

/-!
Re-use the existing full constructor-reference reader and the bound
initializer. Match every receiver, alias, subsequent accessor, assertion
kind and descriptor bit. No descriptor getter can stand for its result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlBoundFields
open Values Objects


open Intl.Bound (Service)
open PromiseMethod (take)
open GeneratorMeta (ascii)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlConstruction.lexAll

inductive Profile where
  | plain | property | array
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Request where
  | length (n : Nat)
  | name (t : Text)
  | order (x y : Text)
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Program where
  | back (service expected : Intl.Service)
  | cache (service : Service)
  | inspect (service : Service) (test : Request)
  deriving Repr, Lean.ToExpr, DecidableEq

def Program.profile : Program → Profile
  | .inspect _ (.order ..) => .array
  | .inspect .. => .property
  | _ => .plain

def receiver : Service → String
  | .collator => "collator"
  | .date => "dateTimeFormat"
  | .number => "numberFormat"

def other (s : Service) := "other" ++ s.name

namespace Read
abbrev Words := List Runtime.Lexeme
def literal (s : String) := Runtime.Lexeme.str (ascii s)

def back (ts : Tokens) : Option Program := do
  let ⟨s,.back e⟩ ← IntlConstruction.Read.back ts | none
  return .back s e

def label : Service → String
  | .collator => "collator"
  | .date => "date time formatter"
  | .number => "number formatter"

def cache (ts : Tokens) : Option Program := do
  let (name,t) ← ProtoRealm.Read.word (← take [.word "var"] ts)
  let (n,t) ← ProtoRealm.Read.word (← take [.eq,.word "new",.word "Intl",.dot] t)
  let s ← IntlBound.Read.family n
  guard (name = receiver s)
  let f := s.key
  let [] ← take [.lp,.rp,.semi,.word "var",.word f,.eq,.word name,.dot,.word f,.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word "typeof",.word f,.comma,literal "function",.comma,
    literal (f ++ " getter returns a function object"),.rp,.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word name,.dot,.word f,.comma,.word f,.comma,
    literal (f ++ " getter returns the same bound " ++ f ++ " function"),.rp,.semi,
    .word "var",.word (other s),.eq,.word "new",.word "Intl",.dot,.word n,.lp,.rp,.semi,
    .word "assert",.dot,.word "notSameValue",.lp,.word (other s),.dot,.word f,.comma,.word f,.comma,
    literal (f ++ " functions are bound to a single " ++ label s),.rp,.semi] t | none
  return .cache s

def field (k : Text) : PromiseMethod.Reader Request
  | ⟨.number n,_⟩::t => do
    guard (k = ascii "length" ∧ n ≤ 10)
    return (.length n,t)
  | ⟨.str v,_⟩::t => do
    guard (k = ascii "name")
    return (.name v,t)
  | _ => none

def property (name : String) (ts : Tokens) : Option Request := do
  let ⟨.str k,_⟩::u ← take [.word "verifyProperty",.lp,.word name,.comma] ts | none
  let (r,t) ← field k (← take [.comma,.lc,.word "value",.colon] u)
  let t ← take [.comma,.word "writable",.colon,.word "false",.comma,.word "enumerable",.colon,
    .word "false",.comma,.word "configurable",.colon,.word "true"] t
  let u := match t with | ⟨.comma,_⟩::u => u | _ => t
  let [] ← take [.rc,.rp,.semi] u | none
  return r

def keys (name : String) (ts : Tokens) : Option Request := do
  let ⟨.str a,_⟩::⟨.comma,_⟩::⟨.str b,_⟩::t ← take [.word "assert",.dot,.word "compareArray",.lp,
    .word "Object",.dot,.word "getOwnPropertyNames",.lp,.word name,.rp,.comma,.lb] ts | none
  let [] ← take [.rb,.rp,.semi] t | none
  return .order a b

def inspect (ts : Tokens) : Option Program := do
  let (name,t) ← ProtoRealm.Read.word (← take [.word "var"] ts)
  let (⟨s,.instance⟩,u) ← IntlBound.Read.init (← take [.eq] t) | none
  guard (name = IntlBound.alias s)
  let rest ← take [.semi] u
  let r ← property name rest <|> keys name rest
  return .inspect s r

end Read

def parse (ts : Tokens) : Option Program := Read.back ts <|> Read.cache ts <|> Read.inspect ts
end JsProof.Test262.IntlBoundFields

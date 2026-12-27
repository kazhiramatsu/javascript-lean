import ObjectClassConstructor
import Test262ClassOverrideRealm

/-!
A closed family of heritage candidates. The syntax records the actual
target, the form of wrapping, diagnostic text, expected error kind and
observations. It keeps absent and poisoned prototype access distinct.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassExtends
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open Objects.ClassDefinition (Callable Constructible)

abbrev Tokens := Compound.Tokens
abbrev lexAll := Compound.lexAll

inductive Expected where
  | type | test
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Subject where
  | direct (k : ClassDefinition.Kind)
  | bound (k : ClassDefinition.Kind)
  | proxy (k : ClassDefinition.Kind)
  | boundPlain | builtinProxy
  deriving Repr, Lean.ToExpr

def Subject.callable : Subject → Callable
  | .direct k => .nonConstructor k
  | .bound k => .bound (.nonConstructor k)
  | .proxy k => .proxy (.nonConstructor k)
  | .boundPlain => .bound .ordinary
  | .builtinProxy => .builtinProxy

inductive Poison where
  | absent
  | getter (message : Text)
  | setter (message : Text)
  | trap (message : Text)
  deriving Repr, Lean.ToExpr

structure Rejection where
  subject : Subject
  poison : Poison
  expected : Expected
  deriving Repr, Lean.ToExpr

structure Getter where
  start : Nat
  first : V
  want : Nat
  reset : Nat
  second : V
  expected : Expected
  after : Nat
  deriving Repr, Lean.ToExpr

structure Invalid where
  primitive : V
  first : Expected
  second : Expected
  prototype : V
  last : Expected
  deriving Repr, Lean.ToExpr

inductive Program where
  | attempts (xs : List Rejection)
  | getter (g : Getter)
  | bound
  | invalid (m : Invalid)
  | sequence (start want : Nat) (label : Text)
  deriving Repr, Lean.ToExpr

namespace Read
open ProtoRealm.Read (take word)
open ProxyOrigin.Read (sameLine stringKey)
open ObjectBox.Read (assertionEnd)
open ClassDefault.Read (natural same postfixIncrement)

def expected (t : Tokens) : Option (Expected × Tokens) := do
  let (v,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] t)
  let t ← take [.comma] t
  match v with
  | "TypeError" => return (.type,t)
  | "Test262Error" => return (.test,t)
  | _ => none

def callback := take [.word "function",.lp,.rp,.lc]

def throws (cls : String) (expression : List Lexeme) (t : Tokens) : Option (Expected × Tokens) := do
  let (e,t) ← expected t
  let t ← take ([.word "class",.word cls,.word "extends"] ++ expression ++ [.lc,.rc,.rc]) (← callback t)
  return (e,← assertionEnd t)

def asyncHead (isAsync : Bool) (t : Tokens) : Option Tokens := do
  if !isAsync then return t
  let t ← take [.word "async"] t
  sameLine t
  return t

def arrow (isAsync : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.lp,.rp] (← asyncHead isAsync t)
  sameLine t
  take [.arrow,.lc,.rc] t

def callable (kind : ClassDefinition.Kind) (named : Bool) (t : Tokens) : Option Tokens := do
  if kind = .arrow then
    let t ← take (if named then [.word "var",.word "fn",.eq] else []) t
    let t ← arrow false t
    return ← take (if named then [.semi] else []) t
  guard (kind = .generator ∨ kind = .asyncGenerator ∨ kind = .asyncFn)
  let t ← asyncHead (decide (kind ≠ .generator)) t
  let t ← take [.word "function"] t
  let t ← take (if kind = .asyncFn then [] else [.star]) t
  let t ← take (if named then [.word "fn"] else []) t
  take [.lp,.rp,.lc,.rc] t

def getter (t : Tokens) : Option (Text × Tokens) := do
  let (msg,t) ← ClassOverride.Read.thrown (← take [.word "get",.colon,.word "function",.lp,.rp] t)
  return (msg,← take [.comma,.rc,.rp,.semi] t)

def descriptor (name : String) (t : Tokens) : Option Tokens := do
  let (k,t) ← stringKey (← take [.word "Object",.dot,.word "defineProperty",.lp,.word name,.comma] t)
  guard (decide (k = key "prototype"))
  take [.comma,.lc] t

def poisoned (name : String) (t : Tokens) : Option (Poison × Tokens) := do
  let (message,t) ← getter (← descriptor name t)
  return (.getter message,t)

def triple (k : ClassDefinition.Kind) (t : Tokens) : Option Program := do
  let poison := decide (k = .arrow ∨ k = .asyncFn)
  let t ← callable k true t
  let (first,t) ← if poison then poisoned "fn" t else some (Poison.absent,t)
  let (a,t) ← throws "A" [.word "fn"] t
  let t ← callable k false (← take [.word "var",.word "bound",.eq,.lp] t)
  let (second,t) ← poisoned "bound" (← take [.rp,.dot,.word "bind",.lp,.rp,.semi] t)
  let (b,t) ← throws "C" [.word "bound"] t
  let t ← callable k false (← take [.word "var",.word "proxy",.eq,.word "new",.word "Proxy",.lp] t)
  let t ← take [.comma,.lc] t
  let (last,t) ← if poison then (getter t).map (fun pair => (Poison.trap pair.1,pair.2))
    else (take [.rc,.rp,.semi] t).map (fun rest => (Poison.absent,rest))
  let (c,[]) ← throws "C" [.word "proxy"] t | none
  return .attempts [⟨.direct k,first,a⟩,⟨.bound k,second,b⟩,⟨.proxy k,last,c⟩]

def classExpr (isAsync : Bool) (t : Tokens) : Option Program := do
  let (e,t) ← expected t
  let t ← take [.lp,.rp] t
  sameLine t
  let t ← take [.arrow,.lc,.word "var",.word "C",.eq,.word "class",.word "extends",.lp] t
  let t ← arrow isAsync t
  let [] ← assertionEnd (← take [.rp,.lc,.rc,.semi,.rc] t) | none
  return .attempts [⟨.direct (if isAsync then .asyncArrow else .arrow),.absent,e⟩]

def proxy (t : Tokens) : Option Program := do
  let (e,[]) ← throws "P" [.word "Proxy"] t | none
  return .attempts [⟨.builtinProxy,.absent,e⟩]
end Read
end JsProof.Test262.ClassExtends

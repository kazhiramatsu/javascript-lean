import Test262IntlConstructionSyntax
import Test262ProtoRealmTerms

/-!
One dynamic function of empty source, optional foreign realm and declared result binding. The reader keeps each replacement value, the dense argument vector and the separately evaluated expected prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Intl (Service Request)
abbrev Tokens := Runtime.Tokens
def lexAll := IntlConstruction.lexAll

inductive Origin where
  | other (lexical : Bool)
  | single
  | custom
  deriving Repr, Lean.ToExpr

def Origin.foreign : Origin → Bool
  | .custom => false
  | _ => true

def Origin.name : Origin → String
  | .custom => "custom"
  | .single => "C"
  | .other _ => "newTarget"

inductive Expect where
  | intrinsic (foreign : Bool) (family : Service)
  | supplied
  deriving Repr, Lean.ToExpr

structure Item where
  value : ProtoRealm.Input
  request : Request
  expected : Expect
  deriving Repr, Lean.ToExpr

structure Program where
  source : Origin
  service : Service
  commands : List Item
  deriving Repr, Lean.ToExpr

namespace Read
open PromiseMethod (take message)
open IntlConstruction.Read (service parent ascii)

def fresh (ts : Tokens) : Option (Origin × String × Tokens) := do
  let ⟨.word decl,_⟩::t := ts | none
  guard (decl = "var" ∨ decl = "const")
  let t ← take [.word "other",.eq,.word "$262",.dot,.word "createRealm",.lp,.rp,
    .dot,.word "global",.semi,.word decl] t
  let ⟨.word target,_⟩::t := t | none
  let t ← take [.eq,.word "new",.word "other",.dot,.word "Function",.lp,.rp,.semi] t
  if target = "C" then
    guard (decl = "var")
    return (.single,"o",t)
  guard (target = "newTarget")
  let lexical := decl == "const"
  let ⟨.word name,_⟩::⟨.semi,_⟩::t ← take [.word (if lexical then "let" else "var")] t | none
  guard (["col","dtf","lf","locale","nf","pr","rtf","seg","sgm"].contains name)
  return (.other lexical,name,t)

def localTarget (ts : Tokens) : Option (Origin × String × Tokens) := do
  let t ← take [.word "var",.word "custom",.eq,.word "new",.word "Function",.lp,.rp,.semi] ts
  return (.custom,"obj",t)

def assignment (mode : Origin) (name : String) (ts : Tokens) :
    Option (ProtoRealm.Input × Tokens) := do
  let (value,t) ← ProtoRealm.Read.supplied (← take [.word mode.name,.dot,.word "prototype",.eq] ts)
  let binding := match mode with
    | .custom => [Runtime.Lexeme.word "const"]
    | .single => [.word "var"]
    | .other _ => []
  let t ← take ([.semi] ++ binding ++ [.word name,.eq,.word "Reflect",.dot,.word "construct",.lp]) t
  return (value,t)

def request : Tokens → Option (Request × Tokens)
  | ⟨.rb,_⟩::t => some (.omitted,t)
  | ⟨.str label,_⟩::⟨.rb,_⟩::t => do
    if label = ascii "en" then return (.tag "en",t)
    guard (label = ascii "de")
    return (.tag "de",t)
  | t => do
    let t ← take [.word "undefined",.comma,.lc,.word "type",.colon,.str (ascii "language"),.rc,.rb] t
    return (.language,t)

def compared (mode : Origin) (ts : Tokens) : Option (Expect × Tokens) := do
  if let some t := take [.word mode.name,.dot,.word "prototype"] ts then
    return (.supplied,← message t)
  let other := take [.word "other",.dot] ts
  guard (!other.isSome || mode.foreign)
  let (s,t) ← service (other.getD ts)
  return (.intrinsic other.isSome s,← message (← take [.dot,.word "prototype"] t))
end Read
end JsProof.Test262.IntlTarget

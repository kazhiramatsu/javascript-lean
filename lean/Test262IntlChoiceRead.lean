import ObjectIntlChoice
import Test262IntlConstructionSyntax

/-!
The selected option key, service, destructuring binding and assertion
are read independently. The conversion body must be exactly a return
of a string literal on the same line. An optional negative call has
its own operand and its own RangeError expectation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlChoice
open Values Objects


open Intl.Options.Choice (Input Target)
open Objects.Intl (Service)
abbrev Tokens := Runtime.Tokens
def lexAll := IntlConstruction.lexAll

structure Trial where
  input : Input
  expected : Text
  deriving Repr, Lean.ToExpr

structure Program where
  target : Target
  trials : List Trial
  extra : Option Text
  deriving Repr, Lean.ToExpr

namespace Read
open PromiseMethod (take)
open IntlConstruction.Read (service ascii assertion)

def input : Tokens → Option (Input × Tokens)
  | ⟨.word "undefined",_⟩::t => some (.missing,t)
  | ⟨.str s,_⟩::t => some (.string s,t)
  | ⟨.lc,_⟩::t => do
    let ⟨.str value,false⟩::t ← take [.word "toString",.lp,.rp,.lc,.word "return"] t | none
    return (.method value,← take [.semi,.rc,.rc] t)
  | _ => none

def rows : Nat → Tokens → Option (List Trial × Tokens)
  | _,⟨.rb,_⟩::t => some ([],t)
  | n+1,⟨.lb,_⟩::t => do
    let (v,t) ← input t
    let ⟨.comma,_⟩::⟨.str answer,_⟩::t := t | none
    let (tail,t) ← rows n (← take [.rb,.comma] t)
    return (⟨v,answer⟩::tail,t)
  | _,_ => none

def identify : Service → String → Option Target
  | .list,"type" => some .listType
  | .list,"style" => some .listStyle
  | .duration,"style" => some .durationStyle
  | .relative,"style" => some .relativeStyle
  | .relative,"numeric" => some .relativeNumeric
  | .segmenter,"granularity" => some .granularity
  | _,_ => none

def bindName (k : Target) :=
  match k.owner with
  | .list => "lf"
  | .relative => "tf"
  | .duration => "df"
  | _ => "segmenter"

def checkProperty (field : String) (k : Target) (binding : String) : Bool :=
  if k = .granularity then decide (binding = "granularity" ∧ field = "granularity")
  else decide (binding = "validOption" ∧ k.key = field)

def prop (v : String) : Tokens → Option (Text × Tokens)
  | ⟨.word "granularity",_⟩::t => do
    guard (v = "granularity")
    return (ascii "granularity",t)
  | ⟨.str name,_⟩::⟨.colon,_⟩::⟨.word actual,_⟩::t => do
    guard (actual = v)
    return (name,t)
  | _ => none

def attempt (k : Target) : Tokens → Option (Option Text)
  | [] => some none
  | ts => do
    guard (k = .granularity)
    let ⟨.arrow,false⟩::t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",
      .comma,.lp,.rp] ts | none
    let ⟨.str bad,_⟩::t ← take [.word "new",.word "Intl",.dot,.word "Segmenter",
      .lp,.lb,.rb,.comma,.lc,.word "granularity",.colon] t | none
    let [] ← take [.rc,.rp,.rp,.semi] t | none
    return some bad
end Read

open Read
open PromiseMethod (take)

def parse (ts : Tokens) : Option Program := do
  let (items,t) ← rows ts.length (← take [.word "const",.word "validOptions",.eq,.lb] ts)
  let ⟨.word bound,_⟩::t ← take [.semi,.word "for",.lp,.word "const",.lb] t | none
  let ⟨.word obj,_⟩::t ← take [.comma,.word "expected",.rb,.word "of",.word "validOptions",
    .rp,.lc,.word "const"] t | none
  let (s,t) ← IntlConstruction.Read.service (← take [.eq,.word "new"] t)
  let (key,t) ← prop bound (← take [.lp,.lb,.rb,.comma,.lc] t)
  let t ← take [.rc,.rp,.semi,.word "const",.word "resolvedOptions",.eq,.word obj,
    .dot,.word "resolvedOptions",.lp,.rp,.semi] t
  let ⟨.word field,_⟩::t ← take (IntlConstruction.Read.assertion ++ [.word "resolvedOptions",.dot]) t | none
  let k ← identify s field
  guard (s = k.owner ∧ obj = bindName k ∧ key = Intl.Options.ascii k.key)
  guard (checkProperty field k bound)
  return ⟨k,items,← attempt k (← take [.comma,.word "expected",.rp,.semi,.rc] t)⟩

end JsProof.Test262.IntlChoice

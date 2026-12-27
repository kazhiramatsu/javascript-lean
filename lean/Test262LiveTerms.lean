import Test262LiveSyntax
import Test262Decimal

/-!
Closed, strict Module expressions and Test262 observations. An unsupported
operation never serves as a witness to assert.throws.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleLive
open Values
open JsProof.Test262.Runtime hiding Datum

namespace Parse

abbrev Reader (α : Type) := Runtime.Parse.Reader α

-- These bindings belong to the harness or occur as implicit references.
def allowed (x : String) : Bool :=
  identifier x && !["assert","ReferenceError","TypeError","undefined"].contains x

theorem default_not_assignable {x : String} (ok : allowed x = true) : x ≠ "*default*" := by
  intro same
  subst x
  have excluded : allowed "*default*" = false := by decide
  rw [excluded] at ok
  cases ok

def binding : Reader String
  | ⟨.word x,_⟩ :: rest => do guard (allowed x); return (x,rest)
  | _ => none

def terminate : Tokens → Option Tokens
  | ⟨.semi,_⟩ :: rest => some rest
  | [] => some []
  | t@⟨.word _,true⟩ :: rest => some (t :: rest)
  | _ => none

def literal : Reader Datum
  | ⟨.str units,_⟩ :: ts => some (.text units,ts)
  | ⟨.tenths n d,_⟩ :: ts => do
    let value ← Decimal.ofRatio false (n*10+d) 10
    return (.number value,ts)
  | ⟨.number n,_⟩ :: ts => some (.number (Number.ofNat n),ts)
  | ⟨.word "true",_⟩ :: ts => some (.flag true,ts)
  | ⟨.word "false",_⟩ :: ts => some (.flag false,ts)
  | ⟨.word "null",_⟩ :: ts => some (.null,ts)
  | ⟨.word "undefined",_⟩ :: ts => some (.undef,ts)
  | _ => none

def member (x : String) : Reader Expr
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.dot,_⟩ :: ⟨.word "next",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ ::
      ⟨.dot,_⟩ :: ⟨.word "value",_⟩ :: ts => some (.call x .generatorNext,ts)
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ts => some (.call x .apply,ts)
  | ⟨.dot,_⟩ :: ⟨.word "name",_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ts => some (.call x .staticName,ts)
  | ⟨.dot,_⟩ :: ⟨.word a,_⟩ :: ⟨.dot,_⟩ :: ⟨.word b,_⟩ :: ts => some (.nested x a b,ts)
  | ⟨.dot,_⟩ :: ⟨.word key,_⟩ :: ts => some (.property x key,ts)
  | ⟨.lb,_⟩ :: ⟨.str units,_⟩ :: ⟨.rb,_⟩ :: ts => do
    return (.property x (← Modules.Parse.ascii units),ts)
  | ts => some (.name x,ts)

def expression : Reader Expr
  | ⟨.word "typeof",_⟩ :: ts => do
    let (x,rest) ← binding ts
    return (.typeOf x,rest)
  | ⟨.word "new",_⟩ :: ts => do
    let (x,⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.dot,_⟩ :: ⟨.word "valueOf",_⟩ ::
        ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: rest) ← binding ts | none
    return (.call x .constructValue,rest)
  | ⟨.str text,_⟩ :: ⟨.word "in",_⟩ :: ts => do
    let (x,rest) ← binding ts
    return (.has (← Modules.Parse.ascii text) x,rest)
  | ts => do
    if let some (d,rest) := literal ts then return (.literal d,rest)
    let (x,rest) ← binding ts
    member x rest

def operation : Reader Operation
  | ⟨.word x,_⟩ :: ⟨.eq,_⟩ :: ts => do
    guard (allowed x)
    let (d,rest) ← literal ts
    return (.assign x d,rest)
  | ts => do
    let (e,rest) ← expression ts
    return (.read e,rest)

def closeAssertion : Tokens → Option Tokens
  | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: ⟨.rp,_⟩ :: ts
  | ⟨.rp,_⟩ :: ts => terminate ts
  | _ => none

def thrown : Reader Cmd
  | ⟨.word ex,_⟩ :: ⟨.comma,_⟩ :: ⟨.word "function",_⟩ ::
      ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.lc,_⟩ :: ts => do
    guard (ex == "TypeError" || ex == "ReferenceError")
    let err ← Runtime.errorName ex
    let (op,⟨.semi,_⟩ :: ⟨.rc,_⟩ :: tail) ← operation ts | none
    return (.throws err op,← closeAssertion tail)
  | _ => none

def assertion : Reader Cmd
  | ⟨.dot,_⟩ :: ⟨.word method,_⟩ :: ⟨.lp,_⟩ :: ts => do
    if method == "throws" then thrown ts
    else
      guard (method == "sameValue" || method == "notSameValue")
      let (left,⟨.comma,_⟩ :: more) ← expression ts | none
      let (right,tail) ← expression more
      return (.observe (method == "sameValue") left right,← closeAssertion tail)
  | ⟨.lp,_⟩ :: ts => do
    let (left,tail) ← expression ts
    return (.observe true left (.literal (.flag true)),← closeAssertion tail)
  | _ => none

end Parse

end JsProof.Test262.ModuleLive

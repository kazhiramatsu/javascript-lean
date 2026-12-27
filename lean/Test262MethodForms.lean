import Test262MethodChecks
import Test262DataViewNumericScan
import Test262GlobalNames

/-! Common forms for strict-disequality guards and Test262 assertions.
Boolean negation is recognized only on Boolean results. Expected
numbers are nonnegative exactly representable integer literals, so
strict equality and SameValue agree on the selected observations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.MethodFacts.Parser
open Constructors (Path)

abbrev Tokens := List Lex.Kind
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def path : Reader Path
  | .word root :: .dot :: .word "prototype" :: .dot :: .word key :: tail =>
    some (⟨root,["prototype",key]⟩,tail)
  | .word root :: .dot :: .word key :: tail => some (⟨root,[key]⟩,tail)
  | _ => none

def samePath (p q : Path) := decide (p.names = q.names)

inductive Read where
  | own (p : Path)
  | enumerable (p : Path)
  | delete (p : Path)
  | prototype (p : Path)
  | length (p : Path)
  | variableName (name : String)
  | instanceOf (name : String)

def Read.boolean : Read → Bool
  | .own _ | .enumerable _ | .delete _ | .instanceOf _ => true
  | _ => false

inductive Expected where
  | flag (b : Bool)
  | arity (n : Nat)
  | undef
  | binding (name : String)

def expected : Reader Expected
  | .word "true" :: xs => some (.flag true,xs)
  | .word "false" :: xs => some (.flag false,xs)
  | .word "undefined" :: xs => some (.undef,xs)
  | .decimal n :: xs => if n ≤ 2^53 then some (.arity n,xs) else none
  | .word name :: xs => do
    guard (Realm.scriptIdentifier name)
    return (.binding name,xs)
  | _ => none

def access (base : Path) : Reader Read
  | .dot :: .word "hasOwnProperty" :: .lp :: .text units :: .rp :: xs => do
    guard (units = lengthUnits)
    return (.own base,xs)
  | .dot :: .word "propertyIsEnumerable" :: .lp :: .text units :: .rp :: xs => do
    guard (units = lengthUnits)
    return (.enumerable base,xs)
  | .dot :: .word "prototype" :: xs => some (.prototype base,xs)
  | .dot :: .word "length" :: xs => some (.length base,xs)
  | _ => none

def read : Reader Read
  | .word "delete" :: xs => do
    let (p,.dot :: .word "length" :: tail) ← path xs | none
    return (.delete p,tail)
  | .word name :: .word "instanceof" :: .word "TypeError" :: xs => do
    guard (Realm.scriptIdentifier name)
    return (.instanceOf name,xs)
  | ts => do
    if let some (p,xs) := path ts then return ← access p xs
    let .word name :: xs := ts | none
    guard (Realm.scriptIdentifier name)
    return (.variableName name,xs)

def wrapped : Reader Read
  | .lp :: xs => do
    let (v,.rp :: tail) ← read xs | none
    return (v,tail)
  | xs => read xs

def close : Tokens → Option Tokens
  | .comma :: .text _ :: .rp :: .semi :: xs | .rp :: .semi :: xs => some xs
  | .comma :: .text _ :: .rp :: .rc :: xs | .rp :: .rc :: xs => some (.rc :: xs)
  | [.comma,.text _,.rp] | [.rp] => some []
  | _ => none

def throwMessage : Tokens → Option Tokens
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .text _ :: xs => do
    let rest ← match xs with
      | .sign false :: tail => Prod.snd <$> wrapped tail
      | tail => some tail
    match rest with
    | .rp :: .semi :: .rc :: more | .rp :: .rc :: more => return more
    | _ => none
  | _ => none

def truth (want : Bool) : Reader (Read × Expected) := fun ts => do
  let (positive,xs) := match ts with
    | .bang :: .bang :: tail => (want,tail)
    | .bang :: tail => (!want,tail)
    | tail => (want,tail)
  let (v,rest) ← wrapped xs
  guard v.boolean
  return ((v,.flag positive),rest)

def condition : Reader (Read × Expected) := fun ts => do
  if let some (actual,.equal true true :: tail) := wrapped ts then
    let (goal,rest) ← expected tail
    return ((actual,goal),rest)
  truth false ts

def guarded : Reader (Read × Expected)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let (actual,.comma :: tail) ← wrapped xs | none
    let (goal,rest) ← expected tail
    return ((actual,goal),← close rest)
  | .word "assert" :: .lp :: xs => do
    let (pair,tail) ← truth true xs
    return (pair,← close tail)
  | .word "if" :: .lp :: xs => do
    let (pair,.rp :: .lc :: tail) ← condition xs | none
    return (pair,← throwMessage tail)
  | _ => none

end JsProof.Test262.MethodFacts.Parser

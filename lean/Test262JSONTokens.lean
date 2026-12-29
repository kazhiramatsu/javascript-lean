import Test262JSONCharacters
import Test262ModuleJSONLex

/-! Lex JSON independently of any decimal conversion. All exponent
and digit lengths participate in syntax recognition. The bounds of
RoundMVResult are checked later, only for numeric evaluation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONGrammar
open Values
open ModuleJSON.Data (DecimalParts)

def space (u : Nat) := u == 9 || u == 10 || u == 13 || u == 32

def trim (xs : Text) := xs.dropWhile space

def digit (u : Nat) := 48 ≤ u && u ≤ 57

def digits : Text → Text × Text
  | [] => ([],[])
  | u::us =>
    if digit u then
      let (head,rest) := digits us
      (u::head,rest)
    else ([],u::us)

def magnitude (n : Nat) (xs : Text) := xs.foldl (fun v d => v*10+(d-48)) n

def required (xs : Text) : Option (Text × Text) := do
  let (ds,rest) := digits xs
  guard (!ds.isEmpty)
  return (ds,rest)

def fraction : Text → Option (Text × Text)
  | 46::xs => required xs
  | xs => some ([],xs)

def exponent : Text → Option (Int × Text)
  | 69::xs | 101::xs => do
    let (negative,xs) := match xs with
      | 45::t => (true,t)
      | 43::t => (false,t)
      | t => (false,t)
    let (ds,rest) ← required xs
    let n : Int := .ofNat (magnitude 0 ds)
    return (if negative then -n else n,rest)
  | t => some (0,t)

def decimal (xs : Text) : Option (DecimalParts × Text) := do
  let (neg,xs) := match xs with
    | 45::t => (true,t)
    | t => (false,t)
  let c::t := xs | none
  guard (digit c)
  let (more,left) := digits t
  guard (c != 48 || more.isEmpty)
  let (frac,rest) ← fraction left
  let (power,rest) ← exponent rest
  return (⟨neg,magnitude (c-48) (more++frac),power - .ofNat frac.length⟩,rest)

inductive Scalar where
  | text (units : Text)
  | number (parts : DecimalParts)
  | null | flag (b : Bool)
  deriving Repr

inductive Token where
  | scalar (a : Scalar)
  | square | squareEnd | brace | braceEnd | colon | comma
  deriving Repr

def token : Text → Option (Token × Text)
  | 91::t => some (.square,t)
  | 93::t => some (.squareEnd,t)
  | 123::t => some (.brace,t)
  | 125::t => some (.braceEnd,t)
  | 58::t => some (.colon,t)
  | 44::t => some (.comma,t)
  | 110::117::108::108::t => some (.scalar .null,t)
  | 116::114::117::101::t => some (.scalar (.flag true),t)
  | 102::97::108::115::101::t => some (.scalar (.flag false),t)
  | 34::t => do
    let (units,tail) ← quoted .body t
    return (.scalar (.text units),tail)
  | xs => do
    let (value,tail) ← decimal xs
    return (.scalar (.number value),tail)

theorem text_iff {xs value tail} :
    token (34::xs) = some (.scalar (.text value),tail) ↔ Characters .body xs value tail := by
  rw [← quoted_iff,token]
  cases quoted .body xs with
  | none => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | some pair =>
    obtain ⟨a,b⟩ := pair
    exact ⟨(fun h => by cases h; rfl), (fun h => by cases h; rfl)⟩

end JsProof.Test262.JSONGrammar

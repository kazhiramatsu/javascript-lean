import Test262TemporalLex

/-!
Closed constructor arguments. Pass signed exact Numbers through the
binary64 integer conversion and normalize a possible negative zero to
the mathematical integer zero. Decimal BigInts retain all digits.
Only ISO calendar inputs and the UTC time zone are handled here.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalConstruct
open Values Objects Objects.Temporal
open GeneratorMeta (ascii key)
open TemporalLex

inductive Literal where
  | integer (z : Int)
  | big (z : Int)
  | text (s : Text)
  | missing
  deriving Repr, Lean.ToExpr

def Literal.safe : Literal → Bool
  | .integer z => decide (z.natAbs ≤ 2^53)
  | _ => true

def Literal.value : Literal → Objects.Value
  | .integer z => .primitive (.number (.ofInt z))
  | .big z => .primitive (.big z)
  | .text s => .primitive (.text s)
  | .missing => .undef

def Literal.Exact : Literal → Prop
  | .integer z =>
    (Number.ofInt z).finiteUnits = some (decide (z < 0),z.natAbs*2^1074)
  | _ => True

theorem Literal.exact_value {x : Literal} (ok : x.safe = true) : x.Exact := by
  cases x with
  | integer z => exact Number.int_exact (of_decide_eq_true ok)
  | _ => trivial

def literal : Reader Literal
  | ⟨.js (.number n),_⟩::ts => some (.integer n,ts)
  | ⟨.js .minus,_⟩::⟨.js (.number n),_⟩::ts => some (.integer (-(n : Int)),ts)
  | ⟨.big n,_⟩::ts => some (.big n,ts)
  | ⟨.js .minus,_⟩::⟨.big n,_⟩::ts => some (.big (-(n : Int)),ts)
  | ⟨.js (.str s),_⟩::ts => some (.text s,ts)
  | ⟨.js (.word "undefined"),_⟩::ts => some (.missing,ts)
  | _ => none

def atIndex : List Literal → Nat → Option Literal
  | [],_ => none
  | x :: _,0 => some x
  | _ :: xs,n+1 => atIndex xs n

def numbers (xs : List Literal) (i : Nat) (fallback : Option Int := some 0) : Option Int :=
  match (atIndex xs i) with
  | some (.integer n) => some n
  | none | some .missing => fallback
  | _ => none

def natural (xs : List Literal) (i : Nat) (fallback : Option Int := some 0) : Option Nat := do
  let .ofNat n ← numbers xs i fallback | none
  return n

def date (xs : List Literal) : Option Date := do
  return ⟨← numbers xs 0 none,← natural xs 1 none,← natural xs 2 none⟩

def time (xs : List Literal) : Option Time := do
  return ⟨← natural xs 0,← natural xs 1,← natural xs 2,
    ← natural xs 3,← natural xs 4,← natural xs 5⟩

def duration (xs : List Literal) : Option Duration := do
  return ⟨← numbers xs 0,← numbers xs 1,← numbers xs 2,← numbers xs 3,← numbers xs 4,
    ← numbers xs 5,← numbers xs 6,← numbers xs 7,← numbers xs 8,← numbers xs 9⟩

def iso : Option Literal → Bool
  | none | some .missing => true
  | some (.text s) => decide (s = ascii "iso8601")
  | _ => false

def convert (xs : List Literal) : Family → Option Payload
  | .instant => do
    let [.big n] := xs | none
    return .instant n
  | .zonedDateTime => do
    let .big n::.text zone::_ := xs | none
    guard (zone = ascii "UTC" ∧ iso (atIndex xs 2))
    return .zonedUTC n
  | .duration => return .duration (← duration xs)
  | .time => return .time (← time xs)
  | .date => do
    guard (iso (atIndex xs 3))
    return .date (← date xs)
  | .dateTime => do
    guard (iso (atIndex xs 9))
    return .dateTime (← date xs) (← time (xs.drop 3))
  | .yearMonth => do
    guard (iso (atIndex xs 2))
    return .yearMonth ⟨← numbers xs 0 none,← natural xs 1 none,← natural xs 3 (some 1)⟩
  | .monthDay => do
    guard (iso (atIndex xs 2))
    return .monthDay ⟨← numbers xs 3 (some 1972),← natural xs 0 none,← natural xs 1 none⟩

structure Input where
  family : Family
  args : List Literal
  deriving Repr, Lean.ToExpr

def Input.evaluate (input : Input) : Option Payload := do
  guard (input.args.all Literal.safe)
  let v ← convert input.args input.family
  guard (v.family = input.family ∧ v.valid = true)
  return v

def Input.Valid (p : Input) (v : Payload) : Prop :=
  (∀ a, a ∈ p.args → a.Exact) ∧ convert p.args p.family = some v ∧
    v.family = p.family ∧ v.valid = true

theorem exact_args {xs : List Literal} (ok : xs.all Literal.safe = true) :
    ∀ a, a ∈ xs → a.Exact := by
  induction xs with
  | nil => intro a m; cases m
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    intro a m
    cases m with
    | head => exact Literal.exact_value ok.1
    | tail _ more => exact ih ok.2 _ more

theorem valid {input : Input} {v : Payload} (ok : input.evaluate = some v) : input.Valid v := by
  unfold Input.evaluate at ok
  cases exacts : input.args.all Literal.safe with
  | false => rw [exacts] at ok; cases ok
  | true =>
    rw [exacts] at ok
    change (convert input.args input.family).bind _ = _ at ok
    cases hit : convert input.args input.family with
    | none => rw [hit] at ok; cases ok
    | some data =>
      rw [hit] at ok
      by_cases yes : data.family = input.family ∧ data.valid = true
      · simp only [Option.bind_some,guard,yes] at ok
        cases ok
        exact ⟨exact_args exacts,hit,yes⟩
      · simp only [Option.bind_some,guard,yes,ite_false] at ok
        cases ok

def argumentList : Nat → Reader (List Literal)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rp] ts then return ([],t)
    let (x,t) ← literal ts
    if let some t := take [.rp] t then return ([x],t)
    let (rest,t) ← argumentList n (← take [.comma] t)
    return (x::rest,t)

def construct (ts : Tokens) : Option (Input × Tokens) := do
  let (f,t) ← family (← take [.word "new"] ts)
  let (xs,t) ← argumentList 11 (← take [.lp] t)
  return (⟨f,xs⟩,t)

end JsProof.Test262.TemporalConstruct

import Test262TemporalRoundObject

/-!
The expected fields are used only in the final assertion. Trailing
bindings use their declared zero defaults. Required positions and
array holes are never replaced by fabricated observations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
namespace JsProof.Test262.TemporalRound
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open TemporalOptions (Clean Visible fieldKey)
open TemporalConstruct (Input Literal)
open Rounding (Mode)
open GeneratorMeta (V key ascii unpack guarded)
open Values (Text)

variable {S : Type} {w v z : World S} {r : Realm} {i j : ObjectId} {f : Family}
  {m : Mode} {u : Objects.Temporal.Options.Measure} {strict : Bool}

inductive View where
  | epoch | time | dateTime
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Expect where
  | epoch (n : Int)
  | fields (xs : List Literal)
  deriving Repr, Lean.ToExpr

structure Row where
  unit : Text
  target : Expect
  deriving Repr, Lean.ToExpr

def pad (arity : Nat) (xs : List Literal) := xs ++ List.replicate (arity-xs.length) (Literal.integer 0)

def observes : View → Payload → Expect → Bool
  | .epoch,.instant x,.epoch y | .epoch,.zonedUTC x,.epoch y => decide (x = y)
  | .time,v,.fields xs => decide (1 ≤ xs.length) && TemporalHelpers.check v .time (pad 6 xs)
  | .dateTime,v,.fields xs => decide (4 ≤ xs.length) && TemporalHelpers.check v .dateTime (pad 10 xs)
  | _,_,_ => false

inductive Observed : View → Payload → Expect → Prop where
  | instant (x : Int) : Observed .epoch (.instant x) (.epoch x)
  | zone (x : Int) : Observed .epoch (.zonedUTC x) (.epoch x)
  | time {v xs} : 1 ≤ xs.length → TemporalHelpers.Matches v .time (pad 6 xs) →
      Observed .time v (.fields xs)
  | dateTime {v xs} : 4 ≤ xs.length → TemporalHelpers.Matches v .dateTime (pad 10 xs) →
      Observed .dateTime v (.fields xs)

theorem observed {f v b} (ok : observes f v b = true) : Observed f v b := by
  unfold observes at ok
  split at ok
  · rw [of_decide_eq_true ok]
    exact .instant _
  · rw [of_decide_eq_true ok]
    exact .zone _
  · obtain ⟨n,eq⟩ := Bool.and_eq_true_iff.mp ok
    exact .time (of_decide_eq_true n) (TemporalHelpers.matches_check eq)
  · obtain ⟨n,eq⟩ := Bool.and_eq_true_iff.mp ok
    exact .dateTime (of_decide_eq_true n) (TemporalHelpers.matches_check eq)
  · cases ok

def evaluate (p : Point) (m : Mode) (x : Text) : Option Payload := do
  let u ← Options.unitName x
  let v ← Rounding.compute m u p.offset p.payload
  guard v.valid
  return v

def test (p : Point) (view : View) (m : Mode) (b : Row) : Bool :=
  let args : Args := ⟨b.unit,ascii m.name,none⟩
  args.accepts .round p.payload.family &&
    (evaluate p m b.unit).any (fun v => observes view v b.target)

structure Result (p : Point) (m : Mode) (x : Text) (v : Payload) : Prop where
  options : Args.accepts ⟨x,ascii m.name,none⟩ .round p.payload.family = true
  rounded : ∃ u, Options.unitName x = some u ∧ Rounding.Rounded m u p.offset p.payload v
  valid : v.valid = true

theorem tested {p view b} (ok : test p view m b = true) :
    ∃ v, Result p m b.unit v ∧ Observed view v b.target := by
  obtain ⟨opts,hit⟩ := Bool.and_eq_true_iff.mp ok
  cases eq : evaluate p m b.unit with
  | none => rw [eq] at hit; cases hit
  | some v =>
    rw [eq] at hit
    obtain ⟨u,name,rest⟩ := unpack eq
    obtain ⟨val,ran,rest⟩ := unpack rest
    obtain ⟨_,good,endValue⟩ := unpack rest
    cases endValue
    exact ⟨_,⟨opts,⟨_,name,Rounding.computed ran⟩,guarded good⟩,observed hit⟩

end JsProof.Test262.TemporalRound

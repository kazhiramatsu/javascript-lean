import Test262TemporalDisplayRoundInvoke

/-!
Resolve the expected strings from literals or from two lexical bindings.
Retain the for-of loop and its object shorthand as an iteration.
A thrown completion is distinct from any expected string.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayRound
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live Ready Caught)
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Entries Bag Pristine Seen)
open TemporalStringPrecision (Query Saved Observed Bound bound site)
open Objects.Temporal.Options (Field Measure Step)
open Objects.Temporal.DisplayRound
open TemporalDisplayPlural (Built build str)
open TemporalDisplayUnits (Context)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open GeneratorMeta (key V ascii)
open Rounding (Mode)
variable {v : Payload} {s x y : Text} {xs : List Text} {f : Family}
variable {S : Type} {r : Realm} {fn i j k m a : ObjectId} {w t z h : World S}
variable {strict : Bool} {b : Bag} {n : Nat} {mode : Mode}

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

inductive Expect where
  | literal (s : Text)
  | down
  | up
  | fail
  deriving Lean.ToExpr

abbrev Labels := Option (Text × Text)

def wanted : Labels → Expect → Option (Option Text)
  | _,.literal s => some (some s)
  | some (x,_),.down => some (some x)
  | some (_,y),.up => some (some y)
  | _,.fail => some none
  | _,_ => none

abbrev Row := Bag × Expect

def test (v : Payload) (l : Labels) (row : Row) :=
  (wanted l row.2).any fun s => Call.check v ⟨row.1,s⟩

def argument (d val : V) (s : Text) : Call :=
  ⟨.literal [(.roundingMode,val),(.fractionalSecondDigits,d)],some s⟩

inductive Body where
  | calls (labels : Labels) (rows : List Row)
  | loop (modes : List Text) (digits : V) (s : Text)
  deriving Lean.ToExpr

def Body.good (v : Payload) : Body → Bool
  | .calls l rows => !rows.isEmpty && rows.all (test v l)
  | .loop names d s => decide (0 < names.length ∧ (names.map str).length ≤ Arrays.maxLength) &&
      (names.map str).all fun m => Call.check v (argument d m s)

structure Phase where
  name : String
  input : Input
  body : Body
  deriving Lean.ToExpr

structure Program where
  first : Phase
  second : Option Phase
  deriving Lean.ToExpr

def Phase.good (p : Phase) :=
  p.input.evaluate.any fun v => Body.good v p.body

def check (p : Program) :=
  let f := p.first.input.family
  decide (f = .time ∨ f = .dateTime ∨ f = .instant ∨ f = .zonedDateTime) &&
    (site f).target.admitted && p.first.good &&
      match p.second with
      | none => true
      | some q => decide (p.first.name ≠ q.name ∧ f = q.input.family) && q.good

end JsProof.Test262.TemporalDisplayRound

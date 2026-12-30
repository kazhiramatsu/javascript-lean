import Test262TemporalNewRequired
import Test262TemporalRelationsScope
import Test262TemporalHelpers
import Test262TemporalInfinityLex
import ObjectTemporalProjection
import ObjectTemporalIncrement

/-!
Keep the sign bit at the call boundary. Temporal's integer fields use
mathematical zero, while the helper compares the expected values with
SameValue. The optional reference year of assertPlainMonthDay is checked
separately from its month code and day.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalParameters
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalHelpers (Helper)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalNewRequired (Home)
open TemporalRelations (Pending)
open TopLevel (Goal Env)

inductive Atom where
  | normal (x : Literal)
  | negZero
  deriving Repr, Lean.ToExpr

def Atom.input : Atom → Literal
  | .normal x => x
  | .negZero => .integer 0

def Atom.raw : Atom → V
  | .normal x => x.value
  | .negZero => .primitive (.number .negZero)

def Atom.positiveZero : Atom → Bool
  | .normal _ => true
  | .negZero => false

inductive Seed where
  | empty
  | scalar (id : String) (v : Atom)
  | array (id : String) (items : List Atom)
  deriving Repr, Lean.ToExpr

def Seed.keys : Seed → List Key
  | .empty => []
  | .scalar name _ | .array name _ => [key name]

def Seed.items : Seed → List Atom
  | .empty => []
  | .scalar _ v => [v]
  | .array _ vs => vs

def Seed.values (s : Seed) := s.items.map Atom.raw

def Seed.check (s : Seed) :=
  decide (s.values.length ≤ Arrays.maxLength) && s.items.all (fun x => x.input.safe)

structure Terms where
  useSeed : Bool
  rest : List Atom
  deriving Repr, Lean.ToExpr

def Terms.expand (xs : Terms) (s : Seed) : List Atom :=
  if xs.useSeed then s.items ++ xs.rest else xs.rest

structure Row where
  binding : Option String
  args : Terms
  fields : Terms
  referenceYear : Option Int
  objectCheck : Bool
  calendarCheck : Bool
  deriving Repr, Lean.ToExpr

def Row.keys (x : Row) := x.binding.toList.map key

structure Program where
  helper : Helper
  seed : Seed
  rows : List Row
  deriving Repr, Lean.ToExpr

def keys (xs : List Row) := xs.flatMap Row.keys

def Program.keys (p : Program) := p.seed.keys ++ TemporalParameters.keys p.rows
def Program.family (p : Program) := p.helper.family

def constructor (h : Helper) (s : Seed) (x : Row) : Input :=
  ⟨h.family, (x.args.expand s).map Atom.input⟩

def expected (s : Seed) (x : Row) := (x.fields.expand s).map Atom.input

def ordinary (v : Payload) (h : Helper) (xs : List Literal) : Option Int → Bool
  | none => TemporalHelpers.check v h xs
  | some year => match v with
    | .monthDay d => decide (year = d.year) && (Literal.integer year).safe &&
        TemporalHelpers.check (.monthDay {d with year := 1972}) h xs
    | _ => false

def matchesFields (v : Payload) (h : Helper) (s : Seed) (x : Row) :=
  (x.fields.expand s).all Atom.positiveZero &&
    ordinary v h (expected s x) x.referenceYear &&
    (!x.calendarCheck || decide (Projection.read v "calendarId" = some (.text (ascii "iso8601"))))

def Legal (s : Seed) (ts : Terms) := ts.useSeed = true → s ≠ .empty

def available (s : Seed) (ts : Terms) := !(ts.useSeed && (match s with
  | .empty => true
  | _ => false))

theorem legal {s ts} (ok : available s ts = true) : Legal s ts := by
  intro use bad
  subst s
  rw [available,use] at ok
  cases ok

def rowOK (h : Helper) (s : Seed) (x : Row) : Bool :=
  available s x.args && available s x.fields &&
  match (constructor h s x).evaluate with
  | some v => matchesFields v h s x
  | none => false

def check (p : Program) :=
  (TemporalNewRequired.target p.family).admitted &&
    TemporalDay.unique p.keys && p.seed.check && !p.rows.isEmpty &&
    p.rows.all (rowOK p.helper p.seed)

end JsProof.Test262.TemporalParameters

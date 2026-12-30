import ObjectTemporalRoundGuardCalculate
import Test262TemporalRoundUnits
import Test262TemporalStringSeries

/-!
Bind rounding to the actual numeric receiver. The result categories
distinguish an absent argument, an invalid option, a range error during
the calculation and a new instance. Unsupported inputs have no result.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRoundGuard
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Live Ready)
open TemporalTypes (Global TypeErrorInfo Fault)
open TemporalPrecision (Bag Pristine Seen)
open TemporalRound (Point Held Created)
open Objects.Temporal.RoundGuard (Fields Settings Decision Problem Edge)
open Objects.Temporal.Options (Measure Field)
open TemporalTransfer (Bound bound)

inductive Source where
  | ctor (input : Input)
  | fromText (family : Family) (source : Text)
  deriving Lean.ToExpr

def Source.family : Source → Family
  | .ctor input => input.family
  | .fromText f _ => f

def Source.point : Source → Option Point
  | .ctor input => TemporalRound.prepare input
  | .fromText f raw => do
    guard (f = .time ∨ f = .instant)
    let result ← ISO.convert f raw
    return ⟨result.payload,0⟩

inductive Expect where
  | throws (fault : Fault)
  | instance
  deriving Lean.ToExpr, Repr

structure Query where
  arg : Bag
  expect : Expect
  deriving Lean.ToExpr, Repr

inductive Body where
  | list (qs : List Query)
  | each (units : List Text) (n : Number)
  deriving Lean.ToExpr

structure Program where
  receiver : String
  source : Source
  body : Body
  deriving Lean.ToExpr

def site (f : Family) : Site := ⟨f,.round⟩

def Program.site (p : Program) : Site := TemporalRoundGuard.site p.source.family

def config (b : Bag) : Option Fields :=
  b.fields.map (fun x => ⟨x.amount,x.rounding,x.smallest⟩)

def indexed (increment : Number) (unit : Text) : Query :=
  ⟨.literal [(.roundingIncrement,.primitive (.number increment)),
    (.smallestUnit,.primitive (.text unit))],.throws .range⟩

def accepts (expect : Expect) : RoundGuard.Value → Bool
  | .range _ => match expect with
    | .throws .range => true
    | _ => false
  | .normal _ => match expect with
    | .instance => true
    | _ => false

def acceptDecision (p : Point) (e : Expect) : Decision → Bool
  | .reject _ => match e with
    | .throws .range => true
    | _ => false
  | .ready s => (RoundGuard.stage s p.offset p.payload).any (accepts e)

def Query.valid (p : Point) (q : Query) : Bool :=
  if q.arg.supplied then
    (config q.arg).any (fun x => acceptDecision p q.expect (RoundGuard.decideBag p.payload.family x))
  else match q.expect with
    | .throws .type => true
    | _ => false

def Body.valid (p : Point) : Body → Bool
  | .list qs => !qs.isEmpty && qs.all (Query.valid p)
  | .each units n =>
    decide (0 < units.length ∧ units.length ≤ Arrays.maxLength) &&
      units.all (fun u => (indexed n u).valid p)

def check (program : Program) :=
  program.site.target.admitted && RoundGuard.supported program.source.family &&
    program.source.point.any (fun p => program.body.valid p)

end JsProof.Test262.TemporalRoundGuard

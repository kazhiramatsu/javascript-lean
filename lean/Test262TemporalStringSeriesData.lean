import ObjectTemporalStringSeriesParse
import Test262TemporalOffsetMismatch
import Test262TemporalText
import Test262TemporalTransfer

/-!
Keep constructor bindings distinct from the current string. Direct
comparisons and stored results are both supported. Array iteration
resolves its own lexical parameter.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalZoneBag (Kind)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.StringSeries (Point family equal difference Parsed)
open ZoneString (Zone label)

abbrev Op := TemporalZoneBag.Kind

structure Signature where
  zoned : Bool
  op : Op
  deriving DecidableEq, Lean.ToExpr

def Signature.site (s : Signature) : Site := ⟨family s.zoned,s.op.op⟩

theorem listed (s : Signature) : s.site.target.Listed := by
  apply TemporalBuiltin.listed
  rcases s with ⟨_|_,_|_|_|_|_⟩ <;> decide

inductive Policy where
  | omitted | reject | ignore
  deriving DecidableEq, Lean.ToExpr

def Policy.ignored (p : Policy) := decide (p = .ignore)
def Policy.supplied (p : Policy) := decide (p ≠ .omitted)

structure Anchor where
  name : String
  point : Point
  deriving Lean.ToExpr

def Anchor.input (z : Bool) (a : Anchor) : Input :=
  ⟨family z,.big a.point.ns :: if z then [.text (label a.point.zone)] else []⟩

def PointValue (z : Bool) (p : Point) : TemporalRound.Point :=
  ⟨p.payload z,ISO.Bounds.zoneNS p.zone⟩

def Anchor.valid (z : Bool) (a : Anchor) :=
  validInstant a.point.ns && (z || decide (a.point.zone = none)) &&
    decide (ZoneString.identifier (label a.point.zone) = some (.valid a.point.zone)) &&
    decide (TemporalRound.fixed (label a.point.zone) = some (ISO.Bounds.zoneNS a.point.zone))

inductive Expected where
  | range
  | sign (n : Int)
  | truth (b : Bool)
  | stamp (ns : Option Int) (zone : Option Text)
  | span (xs : List Literal)
  deriving Lean.ToExpr

structure Probe where
  peer : String
  later : Bool
  policy : Policy
  bind : Option String
  expect : Expected
  deriving Lean.ToExpr

structure Row where
  arg : Text
  probes : List Probe
  deriving Lean.ToExpr

structure Sweep where
  forOf : Bool
  values : List Text
  probes : List Probe
  deriving Lean.ToExpr

structure Program where
  sig : Signature
  anchors : List Anchor
  rows : List Row
  loop : Option Sweep
  deriving Lean.ToExpr

def find (name : String) (as : List Anchor) := as.find? (fun x => x.name == name)

def Probe.permitted (s : Signature) (as : List Anchor) (q : Probe) :=
  (if s.op = .create then q.peer.isEmpty else (find q.peer as).isSome) &&
    (!q.later || decide (s.op = .compare)) &&
    (!q.policy.supplied || (s.zoned && decide (s.op = .create)))

def Probe.needs (q : Probe) := match q.expect with
  | .span _ => true
  | _ => false

def Program.helpers (p : Program) :=
  p.rows.any (fun r => r.probes.any Probe.needs) ||
    p.loop.any (fun s => s.probes.any Probe.needs)

def Program.declarations (p : Program) :=
  p.anchors.map Anchor.name ++ (p.rows.flatMap (fun r => r.probes.filterMap Probe.bind))

end JsProof.Test262.TemporalStringSeries

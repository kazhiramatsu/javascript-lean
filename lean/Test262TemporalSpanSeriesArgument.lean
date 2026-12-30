import Test262TemporalSpanSeriesRealm

/-!
A string operand is passed as a primitive to the method. Its parsed
date is used only in ToTemporalDate. Object operands retain their actual
identity and their internal slots across options allocation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSpanSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.Options (Measure Field Step)
open TemporalPrecision (Bag Pristine Inspect Seen Bound)
open Objects.Temporal.SpanSeries (Units Request)
open GeneratorMeta (V)
open TemporalPrecision (Env get Context)
open TemporalShiftSeries (Host Api)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
variable {S : Type} {w v t z : World S} {m : Host} {fn i j : ObjectId}
  {r : Realm} {f : Family} {a b : Point} {strict : Bool} {q : Query}

inductive Operand where
  | ref (name : String)
  | text (s : Text)
  deriving Repr, Lean.ToExpr

def Operand.eval (env : Env Point) : Operand → Option Point
  | .ref name => get name env
  | .text s => (TemporalPrecision.Source.fromDate s).point

inductive ValueOf (r : Realm) (w : World S) (loc : Env ObjectId) : Operand → V → Point → Prop where
  | ref {p k x} : get x loc = some k → Held r w p k → ValueOf r w loc (.ref x) (.object k) p
  | text {s p} : TemporalPrecision.Built (.fromDate s) p →
      ValueOf r w loc (.text s) (.primitive (.text s)) p

variable {loc : Env ObjectId} {env : Env Point} {arg : Operand} {value : V}

theorem operand (bound : Bound r w env loc) (ok : arg.eval env = some b) :
    ∃ x, ValueOf r w loc arg x b ∧ b.payload.valid = true := by
  cases arg with
  | text s =>
    have h := TemporalPrecision.built (source := .fromDate s) ok
    exact ⟨_,.text h.1,h.2.2⟩
  | ref x =>
    obtain ⟨j,hit,held⟩ := bound.fetch (x := x) (p := b) ok
    obtain ⟨_,stored,_,valid,_⟩ := held.ready
    cases Option.some.inj (stored.symm.trans held.slot)
    exact ⟨_,.ref hit held,valid⟩

theorem ValueOf.kept (v : ValueOf r w loc arg value b) (ext : w.extendsHeap t) :
    ValueOf r t loc arg value b := by
  cases v with
  | ref h held => exact .ref h (held.more ext)
  | text parsed => exact .text parsed

def arguments (x : V) (id : ObjectId) : Bag → List V
  | .absent => [x]
  | .missing => [x,.undef]
  | .emptyFunction | .literal _ => [x,.object id]

end JsProof.Test262.TemporalSpanSeries

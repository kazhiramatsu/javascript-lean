import ObjectTemporalOffsetMismatch
import Test262TemporalOffsetTypes
import Test262TemporalZoneBag

/-!
An ordinary ISO fields object, one or two Duration instances, or a
single pair for two comparisons. The programs retain object identity
across the default and explicit reject paths.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOffsetMismatch
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Operands)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Part)
open TemporalRound (Held Created Point)
open GeneratorMeta (V key ascii)
open TemporalZoneBag (Civil)
abbrev Action := TemporalZoneBag.Kind
open TemporalOffsetTypes (Home Entry)
open Objects.Temporal.OffsetMismatch (Fields Rejected denied)

structure CivilBag where
  civil : Civil
  offset : Text
  zone : Text
  deriving Lean.ToExpr

def CivilBag.fields (obj : CivilBag) : Fields :=
  ⟨obj.civil.date,obj.civil.clock,obj.offset,obj.zone⟩

def CivilBag.bag (obj : CivilBag) : TemporalTypes.Bag :=
  (.offset,.text obj.offset) :: obj.civil.bag obj.zone

def CivilBag.check (obj : CivilBag) :=
  decide (TemporalTypes.scan obj.bag TemporalOffsetTypes.prior = some .proceed) &&
    decide (TemporalTypes.scan obj.bag [.second,.year] = some .proceed) &&
    decide (OffsetMismatch.interpret obj.fields = some .mismatch)

def invalid (s : Text) :=
  match OffsetMismatch.read s with
  | none => false
  | some f => denied f

theorem invalid_rejects {s : Text} (h : invalid s = true) :
    ∃ f, OffsetMismatch.read s = some f ∧ Rejected f := by
  unfold invalid at h
  split at h
  · cases h
  · exact ⟨_,by assumption,OffsetMismatch.rejected h⟩

inductive Mode where
  | pair
  | largest (unit : Text)
  | smallest (unit : Text)
  | total (unit : Text)
  deriving Lean.ToExpr

def Mode.method : Mode → Method
  | .pair => .compare
  | .largest _ | .smallest _ => .round
  | .total _ => .total

def Mode.valid : Mode → Bool
  | .largest x => decide (Options.read false x .largestUnit = .next)
  | _ => true

structure Example where
  duration : Input
  mode : Mode
  relativeTo : Text
  deriving Lean.ToExpr

def Example.valid (e : Example) (m : Method) :=
  TemporalRelativeReject.prepared e.duration && decide (e.mode.method = m) &&
    e.mode.valid && invalid e.relativeTo

inductive Program where
  | pair (x y : Input) (first second : Text)
  | sequence (m : Method) (first : Example) (second : Option Example)
  | zoned (a : Action) (obj : CivilBag) (also : Option Text)
  deriving Lean.ToExpr

def Program.entry : Program → Entry
  | .pair .. => .relative .compare
  | .sequence m .. => .relative m
  | .zoned a .. => .zoned a

def peer (zone : Text) : Input := ⟨.zonedDateTime,[.big 0,.text zone]⟩

def check : Program → Bool
  | .pair x y s t => TemporalRelativeReject.prepared x && TemporalRelativeReject.prepared y &&
    invalid s && invalid t
  | .sequence m a b => decide (m ≠ .compare) && a.valid m && b.all (·.valid m)
  | .zoned a obj also => obj.check &&
    (if a = .create then also.all invalid else also.isNone && (TemporalRound.prepare (peer obj.zone)).isSome)

end JsProof.Test262.TemporalOffsetMismatch

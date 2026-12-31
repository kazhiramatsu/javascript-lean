import Test262TemporalReplicaEffects

/-!
The helper reads the calendar twice for era canonicalization and then reads the remaining fields in order. Direct comparisons evaluate the result first and the original second. Both operands refer to the same payload value at distinct object identities.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalReplica
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalHelpers (Helper)
open Projection (Scalar)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t z : World S} {f : Family} {i j : ObjectId} {v : Payload}
variable {r : Realm} {a b : World S} {strict : Bool}

inductive Expect where
  | epoch (n : Int)
  | plain (h : Helper) (args : List Literal) (ref : Option Int)
  deriving Lean.ToExpr

def Expect.usesHelper : Expect → Bool
  | .epoch _ => false
  | .plain .. => true

def scalar : Literal → Scalar
  | .integer n => .integer n
  | .big n => .big n
  | .text s => .text s
  | .missing => .missing

structure Read where
  original : Bool
  field : String
  value : Scalar

def read (name : String) (val : Scalar) : Read := ⟨false,name,val⟩
def both (name : String) (val : Scalar) : List Read :=
  [read name val,⟨true,name,val⟩]

def calendar : Scalar := .text (ascii "iso8601")
def era : List Read :=
  [read "calendarId" calendar,read "era" .missing,read "calendarId" calendar,read "eraYear" .missing]

def dateKeys := ["year","month","monthCode","day"]
def timeKeys := ["hour","minute","second","millisecond","microsecond","nanosecond"]

def keys : Helper → List String
  | .date => dateKeys
  | .dateTime => dateKeys ++ timeKeys
  | .time => timeKeys
  | .monthDay => ["monthCode","day"]
  | .yearMonth => ["year","month","monthCode"]
  | .duration => ["years","months","weeks","days","hours","minutes","seconds",
      "milliseconds","microseconds","nanoseconds"]

def equality : Family → List Read
  | .zonedDateTime => both "timeZoneId" (.text (ascii "UTC")) ++ both "calendarId" calendar
  | .instant | .time | .duration => []
  | _ => both "calendarId" calendar

def observations (f : Family) (x : Expect) : List Read :=
  let own := match x with
    | .epoch n => [read "epochNanoseconds" (.big n)]
    | .plain h xs _ =>
      let prefixReads := match h with
        | .date | .dateTime | .yearMonth => era
        | _ => []
      prefixReads ++ List.zipWith (fun k a => read k (scalar a)) (keys h) xs
  own ++ equality f

def Read.ok (v : Payload) (q : Read) :=
  TemporalGetter.registered q.field (fields v.family) &&
    q.value.safe && decide (Projection.read v q.field = some q.value)

def verify (v : Payload) (x : Expect) :=
  (match x with
   | .epoch n => decide (v = .instant n ∨ v = .zonedUTC n)
   | .plain h args ref => TemporalHelpers.check (erased v) h args && checkRef v ref) &&
  (observations v.family x).all (Read.ok v)

def Matches (v : Payload) : Expect → Prop
  | .epoch n => v = .instant n ∨ v = .zonedUTC n
  | .plain h args ref => TemporalHelpers.Matches (erased v) h args ∧ Reference v ref

theorem verifiedFields {x} (ok : verify v x = true) :
    Matches v x ∧ (observations v.family x).all (Read.ok v) = true := by
  rw [verify.eq_def,Bool.and_eq_true] at ok
  refine ⟨?_,ok.2⟩
  cases x with
  | epoch n =>
    change v = .instant n ∨ v = .zonedUTC n
    exact of_decide_eq_true ok.1
  | plain =>
    obtain ⟨eq,ref⟩ := Bool.and_eq_true_iff.mp ok.1
    exact ⟨TemporalHelpers.matches_check eq,reference ref⟩

end JsProof.Test262.TemporalReplica

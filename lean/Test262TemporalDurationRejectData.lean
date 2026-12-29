import Test262TemporalInfinityLex

/-!
Duration-like arguments may also have unrecognized properties. Keep each
source name, including singular forms, and store all data properties. The
ten reads take place later in the order prescribed by ToTemporalPartialDurationRecord.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalDurationReject
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean Global Fault TypeErrorInfo)

inductive Scalar where
  | integer (n : Int)
  | yes
  deriving Lean.ToExpr

def Scalar.value : Scalar → V
  | .integer n => .primitive (.number (.ofInt n))
  | .yes => .primitive (.flag true)

def Scalar.safe : Scalar → Bool
  | .integer n => decide (n.natAbs ≤ 2^53)
  | .yes => true

def Scalar.data (v : Scalar) := Descriptor.data v.value true true true

/-- Last entry first, as in the ordinary-literal field reader. -/
abbrev Fields := List (String × Scalar)

def get (k : Part) : Fields → Option Scalar
  | [] => none
  | (name,v)::rest => if k.key = key name then some v else get k rest

def record (r : Realm) : Fields → Object
  | [] => {prototype := some r.objectProto}
  | (name,v)::xs => (record r xs).put (key name) v.data

theorem own (k : Part) (r : Realm) (xs : Fields) :
    (record r xs).own k.key = (get k xs).map Scalar.data := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨name,v⟩ := p
    rw [record,get]
    by_cases eq : k.key = key name
    · rw [ite_eq_left eq,eq,Object.own_put]; rfl
    · rw [ite_eq_right eq,Object.own_put_other _ eq]
      exact ih

theorem parent (r : Realm) (xs : Fields) : (record r xs).prototype = some r.objectProto := by
  induction xs with
  | nil => rfl
  | cons p xs ih => obtain ⟨_,_⟩ := p; exact ih

inductive Shape where
  | literal (xs : Fields)
  | array
  | arrow
  deriving Lean.ToExpr

def Shape.fields : Shape → Fields
  | .literal xs => xs
  | _ => []

def closure (fn : ObjectId) : Object :=
  {prototype := some fn, properties := [
    (key "name",.data (.primitive (.text [])) false false true),
    (key "length",.data (.primitive (.number (.ofNat 0))) false false true)]}

def build (r : Realm) (fn : ObjectId) : Shape → Object
  | .literal xs => record r xs
  | .array => Arrays.build (some r.arrayProto) 0 []
  | .arrow => closure fn

theorem empty_array (r : Realm) (fn : ObjectId) :
    Arrays.literal (some r.arrayProto) [] = some (build r fn .array) := by rfl

theorem no_own_array (r : Realm) (fn : ObjectId) (k : Part) :
    (build r fn .array).own k.key = none := by cases k <;> rfl

theorem no_own_arrow (r : Realm) (fn : ObjectId) (k : Part) :
    (build r fn .arrow).own k.key = none := by cases k <;> rfl

end JsProof.Test262.TemporalDurationReject

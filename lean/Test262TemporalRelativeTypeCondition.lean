import Test262TemporalRelativeTypeObject

/-!
Compute the constructor argument to assert.throws by the two typeof comparisons. Invalid strings fail ISO parsing. Undefined continues past that conversion and fails later for a different reason. Other primitive values take the TypeError branch.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeType
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site)
open TemporalTypes (Part Fault TypeErrorInfo)
open TemporalRelativeReject (Action Method Operands)
open TemporalRelativeShape (Installed Call)
open TemporalRelativeCalendar (Scope Other)
open TemporalWrong (Make Sample Row)
open GeneratorMeta (V key ascii)
open RelativeType (requiresDate nonzero calendar largest)
open TemporalRound (Point Held)
open Options (Measure)
variable {S : Type} {w t v z : World S} {i j k fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {a : Action} {strict : Bool} {x : V} {d : Duration}

open Values (Datum)
open TemporalCalendar (Open)

def kind : Datum → String
  | .text _ => "string"
  | .undef => "undefined"
  | .null => "object"
  | .flag _ => "boolean"
  | .number _ => "number"
  | .big _ => "bigint"

def expected (x : Datum) : Fault :=
  if kind x == "string" || kind x == "undefined" then .range else .type

def allowedValue : Datum → Bool
  | .text s => RelativeReject.fails .string s
  | _ => true

def scalar (row : Row) :=
  match row.sample with
  | .scalar d => allowedValue d
  | _ => false

inductive Early (w : World S) : V → Fault → Prop where
  | primitive {y} : TemporalCalendar.kind y = true → Early w (.primitive y) .type
  | string {s} : (∀ env, RelativeReject.Denied env .string s) →
      Early w (.primitive (.text s)) .range

inductive Outcome (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (a : Action) (d : Duration) (i : ObjectId) (w z : World S) : Datum → Prop where
  | late : Missing strict r e fn a d i w z → expected .undef = .range →
      Outcome strict r e fn a d i w z .undef
  | early {y} : Call strict r e fn a i i Early (expected y) (.primitive y) w z →
      Outcome strict r e fn a d i w z y

def Line (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (a : Action)
    (d : Duration) (i : ObjectId) (x : V) (w z : World S) :=
  ∃ y label, Open w (.primitive y) (some label) x ∧ Outcome strict r e fn a d i w z y

theorem result {y} (strict : Bool) (h : Context r e fn a d i w)
    (ok : Needs a d) (valid : allowedValue y = true) :
    ∃ z, Outcome strict r e fn a d i w z y ∧ w.extendsHeap z := by
  by_cases isEmpty : y = .undef
  · subst y
    obtain ⟨z,run,wz⟩ := missing strict h ok
    exact ⟨z,.late run rfl,wz⟩
  have bad : ∀ v, w.extendsHeap v → Early v (.primitive y) (expected y) := by
    intro v _
    cases y with
    | undef => exact False.elim (isEmpty rfl)
    | text s => exact .string (RelativeReject.denied (form := .string) (s := s) valid)
    | null | flag _ | number _ | big _ => exact .primitive rfl
  obtain ⟨z,run,wz⟩ := TemporalRelativeShape.call (why := Early) strict h.scope.initial
    h.receiver ok.options (expected y) bad
  exact ⟨z,.early run,wz⟩

end JsProof.Test262.TemporalRelativeType

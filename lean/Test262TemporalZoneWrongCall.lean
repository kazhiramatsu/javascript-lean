import Test262TemporalZoneWrongRealm

/-!
Delegate primitive strings to the same time zone operation as the
successful clock tests. For every accepted row, both the exception
and its effect on the heap are independent of the clock. In particular
no string conversion or user getter is invoked to test an object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneWrong
open Objects Objects.Temporal
open Values (Text Datum)
open GeneratorMeta (V ascii)
open TemporalCalendar (Row Cell Make Sample Wrong)
open TemporalZone (Realm Aux)
open TemporalTypes (TypeErrorInfo Fault errors)

open ZoneString (Clock)
open TemporalZone (Zones)
variable {S : Type} {w t : World S} {k : Now.Kind} {te : TypeErrorInfo} {r : Realm} {e : Aux}
  {d : Bool} {v : V}

def invoke (clock : Clock) (r : Realm) (e : Aux) (te : TypeErrorInfo) (k : Now.Kind) (v : V)
    (w : World S) (zs : Zones) : Option ((Objects.Completion V × World S) × Zones) :=
  match v with
  | .primitive (.text x) => TemporalZone.run clock r e k x w zs
  | other => do
    let f ← failure w other
    return (TemporalInvalid.raiseRange (errors e te f) w,zs)

theorem prior (h : Bad w d v) (r : Realm) (e : Aux) (te : TypeErrorInfo) (k : Now.Kind)
    (clock : Clock) (zs : Zones) :
    invoke clock r e te k v w zs =
      some (TemporalInvalid.raiseRange (errors e te (TemporalWrong.expected d v)) w,zs) := by
  cases h with
  | invalid yes bad =>
    subst d
    exact TemporalZone.prior bad r e k w clock zs
  | wrong bad =>
    have fail := (Bad.wrong (d := d) bad).error
    cases bad with
    | primitive allowed =>
      rename_i a
      cases a <;> first | rfl | cases allowed
    | symbol => rfl
    | missing | duration => unfold invoke;dsimp only;rw [fail];rfl

def Call (strict : Bool) (r : Realm) (e : Aux) (te : TypeErrorInfo) (k : Now.Kind)
    (d : Bool) (v : V) (w t : World S) :=
  let f := TemporalWrong.expected d v
  (TemporalNow.path k.name).Listed ∧
  TemporalBuiltin.Resolved strict w.heap r.root r.method (TemporalNow.path k.name) ∧
  failure w v = some f ∧
  (∀ clock zs, invoke clock r e te k v w zs =
    some (TemporalInvalid.raiseRange (errors e te f) w,zs)) ∧
  TemporalTypes.Caught e te w t f

theorem call (strict : Bool) (live : Live r e te k w) (bad : Bad w d v) :
    ∃ t, Call strict r e te k d v w t ∧ w.extendsHeap t := by
  obtain ⟨t,error,pres⟩ := TemporalZone.exception (live.select (TemporalWrong.expected d v))
  exact ⟨_,⟨(TemporalNow.listed k).1,(live.main.now.read strict).1,bad.error,
    prior bad r e te k,error⟩,pres⟩

end JsProof.Test262.TemporalZoneWrong

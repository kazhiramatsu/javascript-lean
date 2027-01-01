import FlowTemporalParametersConstruct
import FlowTemporalShiftSeriesReturn
import FlowTemporalDeltaSlots

/-!
Use the existing field-reader plan for helper observations. An explicit
reference year is checked against the object's date before substituting
the helper's default year, without weakening exactness or changing the
object in the heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalParametersComposition
open Objects Objects.Temporal TemporalParameters
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalHelpers (Helper)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalNewRequired (Home)
open TemporalRelations (Pending)
open TopLevel (Goal Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S A B : Type} {sys : Machine S} {w u t : World S} {e b c : Env} {s : Seed}
  {g : Goal} {h : Helper} {r : Realm} {err : TypeErrorInfo} {strict : Bool}
  {v : Payload} {i j : ObjectId} {x : Row} {k : Key} {ks : List Key} {a : V} {vs : List V}
  {xs ys : List Row} {p : TemporalParameters.Program} {global : Object} {terms : Terms}


open TemporalAccessorComposition (precise precise_iff)
open TemporalShiftSeriesComposition (verify verify_iff)

def fields (v : Payload) (h : Helper) (values : List Literal) : Option Int → Code S Unit
  | none => verify v h values
  | some year =>
    match v with
    | .monthDay d =>
      seq (ensure (decide (year = d.year))) <|
      seq (ensure (precise (.integer year))) <|
        verify (.monthDay {d with year := 1972}) h values
    | _ => .blocked "reference year requires a month-day receiver"

theorem fields_iff {values : List Literal} {year : Option Int} :
    Runs sys (fields v h values year) w () t ↔ Matched h values v year ∧ w = t := by
  cases year with
  | none =>
    rw [fields,verify_iff]
    constructor
    · exact fun ⟨ok,eq⟩ => ⟨.standard ok,eq⟩
    · rintro ⟨ok,eq⟩
      cases ok with | standard valid => exact ⟨valid,eq⟩
  | some year =>
    constructor
    · intro run
      cases v with
      | monthDay d =>
        rw [fields,test_step,decide_eq_true_eq,test_step,precise_iff,verify_iff] at run
        obtain ⟨rfl,exact,seen,rfl⟩ := run
        exact ⟨.reference exact seen,rfl⟩
      | _ => cases run
    · rintro ⟨ok,rfl⟩
      cases ok with
      | reference exact seen =>
        rw [fields,test_step,decide_eq_true_eq,test_step,precise_iff,verify_iff]
        exact ⟨rfl,exact,seen,rfl⟩

def expectObject (enabled : Bool) (i : ObjectId) : Code S Unit :=
  if enabled then ensure (decide (IntrinsicType.typeOf (fun _ => false) (.object i) =
    GeneratorMeta.str "object")) else .done ()

theorem object_iff :
    Runs sys (expectObject x.objectCheck i) w () t ↔
    (x.objectCheck = true → ∀ calls : IntrinsicType.Callability, calls i = false →
      IntrinsicType.typeOf calls (.object i) = GeneratorMeta.str "object") ∧ w = t := by
  constructor
  · intro run
    constructor
    · intro _ calls ordinary
      rw [IntrinsicType.typeOf,ordinary]
      rfl
    · unfold expectObject at run
      split at run
      · exact (ensure_iff.mp run).2
      · cases run; rfl
  · rintro ⟨ok,rfl⟩
    unfold expectObject
    split
    next enabled => exact ensure_iff.mpr ⟨decide_eq_true (ok enabled _ rfl),rfl⟩
    next => exact .done

def calendar (enabled : Bool) (v : Payload) : Code S Unit :=
  if enabled then ensure (decide (Projection.read v "calendarId" = some (.text (ascii "iso8601"))))
  else .done ()

theorem calendar_iff :
    Runs sys (calendar x.calendarCheck v) w () t ↔ (x.calendarCheck = true →
      Projection.read v "calendarId" = some (.text (ascii "iso8601"))) ∧ w = t := by
  rw [calendar]
  split
  next on => rw [ensure_iff,decide_eq_true_eq,imp_iff_right on]
  next off =>
    rw [Runs.done_iff]
    exact ⟨fun h => ⟨fun yes => (off yes).elim,h.2⟩,fun h => ⟨rfl,h.2⟩⟩

end JsProof.Test262.TemporalParametersComposition

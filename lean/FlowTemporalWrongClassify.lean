import FlowTemporalWrongObject

/-!
Determine the actual result before checking the test's expected fault.
A number cannot fall through to ISO parsing. A string must fail the ISO
inspection, while object failures must follow the field or getter path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrongComposition
open Objects Objects.Temporal TemporalWrong
open TemporalInvalid (Site Realm Fixture Attempt Shared)
open TemporalTypes (Fault Part Global TypeErrorInfo)
open GeneratorMeta (V key ascii str)
open Values (Text Datum Number)
open Like (Target Route)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w u z t : World S} {x v opt : V} {r : Realm}
  {s : Site} {e : TypeErrorInfo} {i j fn getter ctor : ObjectId} {a : Attempt}
  {strict dynamic enabled : Bool} {p : TemporalWrong.Program} {g : Group}
  {route : Route} {target : Target} {k : Part} {fields : List Part} {fault : Fault}
  {xs ys : List Attempt} {vs : List V} {rows : List Row} {label : Text}


open TemporalNumericComposition (reject_iff)

def primitive (route : Route) (x : V) : Code S Fault :=
  seq (TemporalNumericComposition.reject route x) (.done .type)

def classify (route : Route) (opt : V) : V → Code S Fault
  | .primitive (.text text) =>
    seq (ensure (badString route.target text)) (.done .range)
  | .object i => seq (objectInput route.target opt i) (.done .type)
  | .symbol i => primitive route (.symbol i)
  | .primitive d => primitive route (.primitive d)

theorem primitive_bad (run : Runs sys (primitive route x) w fault t) :
    Failure w route opt x fault ∧ w = t := by
  obtain ⟨_,got,done⟩ := seq_iff.mp run
  cases done
  obtain ⟨rejected,eq⟩ := reject_iff.mp got
  exact ⟨.primitive rejected,eq⟩

theorem classify_sound (run : Runs sys (classify route opt x) w fault t) :
    Failure w route opt x fault ∧ w = t := by
  cases x with
  | object i =>
    obtain ⟨_,got,done⟩ := seq_iff.mp run
    cases done
    exact object_iff.mp got
  | symbol => exact primitive_bad run
  | primitive d =>
    cases d with
    | text _ =>
      obtain ⟨bad,done⟩ := test_step.mp run
      cases done
      exact ⟨stringError _ _ bad,rfl⟩
    | _ => exact primitive_bad run

theorem classify_iff :
    Runs sys (classify route opt x) w fault t ↔ Failure w route opt x fault ∧ w = t := by
  refine ⟨classify_sound,?_⟩
  rintro ⟨error,rfl⟩
  cases error with
  | @primitive x bad =>
    have run : Runs sys (primitive route x) w .type w :=
      seq_iff.mpr ⟨_,reject_iff.mpr ⟨bad,rfl⟩,.done⟩
    cases x with
    | symbol => exact run
    | object => rw [Like.rejected_iff] at bad; cases bad
    | primitive d =>
      cases d with
      | text => rw [Like.rejected_iff] at bad; cases bad
      | _ => exact run
  | text _ goal rejected =>
    obtain ⟨_,error,_⟩ := rejected
    refine test_step.mpr ⟨?_,.done⟩
    rw [badString,goal,Option.any,ISO.rejects,error]
  | bare shape empty all bad =>
    exact seq_iff.mpr ⟨_,object_iff.mpr ⟨.bare shape empty all bad,rfl⟩,.done⟩
  | brand shape thrown =>
    exact seq_iff.mpr ⟨_,object_iff.mpr ⟨.brand shape thrown,rfl⟩,.done⟩

theorem fault_unique {other : Fault} (one : Failure w route opt x fault)
    (two : Failure w route opt x other) : fault = other :=
  (deterministic ((classify_iff (sys:=TemporalWorld.system)).mpr ⟨one,rfl⟩)
    (classify_iff.mpr ⟨two,rfl⟩)).1

end JsProof.Test262.TemporalWrongComposition

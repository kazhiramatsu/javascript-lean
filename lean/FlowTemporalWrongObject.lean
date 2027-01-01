import FlowTemporalWrongOverflow
import FlowTemporalFieldsBag

/-!
Check for a missing internal slot and consume the calendar prefix once.
Select the branch from the first own descriptor on the live receiver.
Getter calls reject the unbranded receiver. Other cases must justify the
complete sequence of absent or undefined field reads up to the missing
required input.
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


open TemporalFields (unbranded unbranded_iff)

def rest (target : Target) (opt : V) (i : ObjectId) : Code S Unit :=
  .read fun w =>
    match getterAt w target i with
    | some g => brand target i g
    | none => seq (read i (remaining target)) (missing opt target)

def objectInput (target : Target) (opt : V) (i : ObjectId) : Code S Unit :=
  seq (unbranded i) <| seq (read i (leading target)) (rest target opt i)

theorem object_iff :
    Runs sys (objectInput route.target opt i) w () t ↔
      Failure w route opt (.object i) .type ∧ w = t := by
  rw [objectInput,seq_iff]
  constructor
  · rintro ⟨_,slot,after⟩
    obtain ⟨empty,rfl⟩ := unbranded_iff.mp slot
    rw [read_step_iff,rest,Runs.read_iff] at after
    obtain ⟨lead,run⟩ := after
    cases found : getterAt w route.target i with
    | some g =>
      rw [found] at run
      exact ⟨.brand rfl (accessor_iff.mpr ⟨empty,lead,found⟩),(brand_iff empty found).mp run⟩
    | none =>
      rw [found] at run
      obtain ⟨follow,stop⟩ := read_step_iff.mp run
      obtain ⟨bad,rfl⟩ := missing_iff.mp stop
      refine ⟨.bare rfl empty ?_ bad,rfl⟩
      rw [parts.1]
      exact read_append.mpr ⟨lead,follow⟩
  · rintro ⟨err,rfl⟩
    cases err with
    | primitive bad =>
      rw [Like.rejected_iff] at bad
      cases bad
    | bare _ empty got bad =>
      rw [parts.1] at got
      obtain ⟨lead,follow⟩ := read_append.mp got
      refine ⟨_,unbranded_iff.mpr ⟨empty,rfl⟩,read_step_iff.mpr ⟨lead,?_⟩⟩
      rw [rest,Runs.read_iff,no_getter follow]
      exact read_step_iff.mpr ⟨follow,missing_iff.mpr ⟨bad,rfl⟩⟩
    | brand _ thrown =>
      obtain ⟨empty,lead,found⟩ := accessor_iff.mp thrown
      refine ⟨_,unbranded_iff.mpr ⟨empty,rfl⟩,read_step_iff.mpr ⟨lead,?_⟩⟩
      rw [rest,Runs.read_iff,found]
      exact (brand_iff empty found).mpr rfl

theorem direct_brand (has : AccessorFailure w route.target i getter) (opt : V) :
    Trace (objectInput route.target opt i) w () w ∧
    ¬ Reads w i (untilMissing route.target) := by
  refine ⟨TemporalWorld.trace_iff.mpr (object_iff.mpr ⟨.brand rfl has,rfl⟩),?_⟩
  intro read
  rw [parts.1] at read
  have bad := no_getter (read_append.mp read).2
  rw [(accessor_iff.mp has).2.2] at bad
  cases bad

end JsProof.Test262.TemporalWrongComposition

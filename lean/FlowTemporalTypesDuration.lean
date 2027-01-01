import FlowTemporalFieldsBag
import FlowTemporalInvalidThrow
import Test262TemporalTypes

/-!
Create a duration only after reading the ten fields in specification
order. A subtraction allocates the negated duration afterwards. Neither
allocation may stand for success on an unsupported input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTypesComposition
open Objects Objects.Temporal TemporalWorld TemporalTypes
open TemporalInvalid (Site Realm Ready)
open GeneratorMeta (V key ascii)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u v z : World S}
  {r : TemporalInvalid.Realm} {s : Site} {e : TypeErrorInfo} {strict given : Bool}
  {p : TemporalTypes.Program} {x : V} {i j : ObjectId} {a : Attempt}
  {form : Form} {out : Stage} {args : List V} {xs ys : Bag}

variable {sub : Bool} {d : Duration}

def durationValue (r : TemporalInvalid.Realm) (d : Duration) : Code S Unit :=
  (TemporalFields.create r.prototype (.duration d)).bind fun _ => .done ()

theorem duration_iff : Runs sys (durationValue r d) w () t ↔
    ∃ k, CreatedDuration r w d k t := by
  rw [durationValue,Runs.bind_iff]
  constructor
  · rintro ⟨k,_,made,last⟩
    cases last
    obtain ⟨ok,post⟩ := TemporalFields.create_iff.mp made
    exact ⟨_,ok,post⟩
  · rintro ⟨k,made⟩
    exact ⟨k,_,TemporalFields.create_iff.mpr ⟨made.created,made.state⟩,.done⟩

def result (r : TemporalInvalid.Realm) (xs : Bag) (sub : Bool) : Code S Unit :=
  seq (durationValue r (duration xs))
    (if sub then durationValue r (negateDuration (duration xs)) else .done ())

theorem result_iff : Runs sys (result r xs sub) w () t ↔
    ∃ j u, CreatedDuration r w (duration xs) j u ∧
      if sub then ∃ k, CreatedDuration r u (negateDuration (duration xs)) k t else t = u := by
  have last {v : World S} :
      Runs sys (if sub then durationValue r (negateDuration (duration xs)) else .done ()) v () t ↔
        if sub then ∃ k, CreatedDuration r v (negateDuration (duration xs)) k t else t = v := by
    cases sub with
    | true => exact duration_iff
    | false =>
      exact Runs.done_iff.trans ⟨fun ok => ok.2.symm,fun eq => ⟨rfl,eq.symm⟩⟩
  rw [result,seq_iff]
  constructor
  · rintro ⟨_,first,tail⟩
    obtain ⟨j,made⟩ := duration_iff.mp first
    exact ⟨j,_,made,last.mp tail⟩
  · rintro ⟨j,_,made,tail⟩
    exact ⟨_,duration_iff.mpr ⟨j,made⟩,last.mpr tail⟩

def convertDuration (r : TemporalInvalid.Realm) (xs : Bag) (i : ObjectId) (sub : Bool) :
    Code S Unit :=
  seq (TemporalFields.unbranded i) (seq (ensure (!xs.isEmpty))
    (seq (TemporalFields.proceed i xs durationKeys) (result r xs sub)))

theorem convert_iff : Runs sys (convertDuration r xs i sub) w () t ↔
    ToDuration r w xs i sub t := by
  have nonempty : (!xs.isEmpty) = true ↔ xs ≠ [] := by cases xs <;> simp
  rw [convertDuration,seq_iff]
  constructor
  · rintro ⟨_,start,checks⟩
    obtain ⟨none,rfl⟩ := TemporalFields.unbranded_iff.mp start
    obtain ⟨_,test,more⟩ := seq_iff.mp checks
    obtain ⟨ok,rfl⟩ := ensure_iff.mp test
    obtain ⟨_,fields,last⟩ := seq_iff.mp more
    obtain ⟨read,rfl⟩ := TemporalFields.proceed_iff.mp fields
    exact ⟨none,nonempty.mp ok,read,result_iff.mp last⟩
  · rintro ⟨notTemporal,nonemptyList,access,created⟩
    exact ⟨_,TemporalFields.unbranded_iff.mpr ⟨notTemporal,rfl⟩,seq_iff.mpr
      ⟨_,ensure_iff.mpr ⟨nonempty.mpr nonemptyList,rfl⟩,seq_iff.mpr
        ⟨_,TemporalFields.proceed_iff.mpr ⟨access,rfl⟩,result_iff.mpr created⟩⟩⟩

end JsProof.Test262.TemporalTypesComposition

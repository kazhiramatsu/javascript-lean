import FlowTemporalPrecisionOptions
import Test262TemporalStringPrecision

/-!
Use the prototype-aware Get plan for the entries that are actually
read. Display validates a different set of values than difference
options, and can fail before a setting exists.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringPrecisionComposition
open Objects Objects.Temporal TemporalStringPrecision
open GeneratorMeta (V key)
open Objects.Temporal.Options (Step)
open Objects.Temporal.StringPrecision (Setting printValue Printed)
open TemporalInvalid (Live Realm)
open TemporalPrecision (Bag Pristine)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
variable {S : Type} {r : Realm} {w u t z : World S} {sys : Machine S}
  {strict : Bool} {i j fn : ObjectId} {v : Payload} {f : Family}
  {b : Bag} {cfg : Setting} {q : Query} {p : TemporalStringPrecision.Program}
  {xs ys : List Query}

open TemporalPrecisionComposition (inspect inspect_iff)
variable {s : Step} {ss more : List Step}

theorem inspect_display :
    Flow.Runs sys (inspect i b s) w () t ↔ inspected w i b s ∧ w = t := by
  rw [inspect_iff]
  cases s <;> exact Iff.rfl

def field (i : ObjectId) (b : Bag) (s : Step) : Code S Unit :=
  seq (inspect i b s) (ensure (permitted b s))

theorem field_iff : Flow.Runs sys (field i b s) w () t ↔
    inspected w i b s ∧ permitted b s = true ∧ w = t := by
  rw [field,seq_iff]
  constructor
  · rintro ⟨_,read,test⟩
    obtain ⟨seen,rfl⟩ := inspect_display.mp read
    exact ⟨seen,ensure_iff.mp test⟩
  · exact fun ⟨seen,q⟩ => ⟨_,inspect_display.mpr ⟨seen,rfl⟩,ensure_iff.mpr q⟩

def options (i : ObjectId) (b : Bag) (ss : List Step) : Code S Unit :=
  Flow.Series.compile (field i b) ss

theorem options_iff : Flow.Runs sys (options i b ss) w () t ↔ Trace w i b ss ∧ w = t := by
  induction ss with
  | nil =>
    rw [options,Flow.Series.empty]
    exact (and_iff_right TemporalStringPrecision.Trace.done).symm
  | cons s ss ih =>
    rw [options,Flow.Series.cons]
    constructor
    · rintro ⟨_,first,rest⟩
      obtain ⟨seen,ok,rfl⟩ := field_iff.mp first
      obtain ⟨trace,eq⟩ := ih.mp rest
      exact ⟨.more seen ok trace,eq⟩
    · rintro ⟨trace,rfl⟩
      cases trace with
      | more seen ok rest =>
        exact ⟨_,field_iff.mpr ⟨seen,ok,rfl⟩,ih.mpr ⟨rest,rfl⟩⟩

theorem options_append :
    TemporalWorld.Trace (options i b (ss ++ more)) w () t ↔
      ∃ mid, TemporalWorld.Trace (options i b ss) w () mid ∧
        TemporalWorld.Trace (options i b more) mid () t := Flow.Series.trace_append

theorem permitted_all (h : Trace w i b ss) : ss.all (permitted b) = true := by
  induction h with
  | done => rfl
  | more _ ok _ ih => rw [List.all_cons,Bool.and_eq_true, and_iff_right ok]; exact ih

theorem evaluated (h : Resolved w i f b cfg) : settings f b = some cfg := by
  obtain ⟨ss,found,run,reply⟩ := h
  rw [settings,found]
  exact (ite_eq_left (permitted_all run)).trans reply

def select (i : ObjectId) (f : Family) (b : Bag) : Code S Setting :=
  match Options.readOrder .display f with
  | none => .blocked "missing display read order"
  | some ss => seq (options i b ss) <|
      match TemporalStringPrecision.format b ss with
      | none => .blocked "unsupported display settings"
      | some cfg => .done cfg

theorem select_iff : Flow.Runs sys (select i f b) w cfg t ↔
    Resolved w i f b cfg ∧ w = t := by
  constructor
  · intro step
    rw [select] at step
    cases hit : Options.readOrder .display f with
    | none => rw [hit] at step; cases step
    | some ss =>
      rw [hit] at step
      obtain ⟨_,read,final⟩ := seq_iff.mp step
      obtain ⟨trace,rfl⟩ := options_iff.mp read
      cases value : TemporalStringPrecision.format b ss <;> rw [value] at final <;> cases final
      exact ⟨⟨ss,hit,trace,value⟩,rfl⟩
  · rintro ⟨⟨ss,hit,trace,value⟩,rfl⟩
    simp only [select,hit,value]
    exact seq_iff.mpr ⟨_,options_iff.mpr ⟨trace,rfl⟩,.done⟩

end JsProof.Test262.TemporalStringPrecisionComposition

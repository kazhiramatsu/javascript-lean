import FlowTemporalStringOptionVisibility

/-!
Get from the actual argument for every planned key. Failed
conversions only run beforeReads. Successful conversions also run
afterReads, including the separate unit validation steps.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOptionComposition
open Objects Objects.Temporal Objects.Temporal.CoerceOption TemporalStringOption
open Objects.Temporal.Options (Step Field ascii)
open TemporalInvalid (Realm Live)
open TemporalTypes (TypeErrorInfo Global)
open TemporalRound (Held Created Converted Point)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff allocate allocate_iff)
open TemporalInvalidComposition (test_step)
open Values (Text)
open Rounding (Mode)
variable {p : TemporalStringOption.Program} {a b : Point} {out : TemporalStringOption.Output}
  {arg : Option Point} {m : Mode} {u : Text} {args actual : List V} {x : V}
  {S : Type} {sys : Machine S} {r : Realm} {e : TypeErrorInfo} {i j : ObjectId}
  {w t v z y : World S} {strict : Bool} {s : Sample} {f : Family}

open Objects.Temporal.Options (Decision)
open TemporalWorld (checkAt checkAt_iff)
variable {field : Field} {step : Step} {steps more : List Step}

def getField (p : TemporalStringOption.Program) (j : ObjectId) (x : V) (field : Field) :
    Code S Unit :=
  checkAt 2 j (CoerceOption.key field) (item p.bag x field)

theorem field_iff (vis : Visible w j p.bag x) :
    Flow.Runs sys (getField p j x field) w () t ↔ w = t := by
  rw [getField,checkAt_iff]
  exact and_iff_right (fun call => vis call field)

def earlier (p : TemporalStringOption.Program) (j : ObjectId) (x : V) : Step → Code S Unit
  | .get k => seq (getField p j x k) (ensure (clear p.bag p.plan.kind (.get k)))
  | .validate .. => .blocked "unexpected validation before conversion"

def later (p : TemporalStringOption.Program) (j : ObjectId) (x : V) (s : Step) : Code S Unit :=
  let test : Code S Unit := ensure (decide (s.check p.plan.kind (p.bag.lookup p.reply) = .next))
  match s with
  | .get k => seq (getField p j x k) test
  | .validate .. => test

theorem earlier_iff (vis : Visible w j p.bag x) :
    Flow.Runs sys (earlier p j x step) w () t ↔ clear p.bag p.plan.kind step = true ∧ w = t := by
  cases step with
  | validate => exact ⟨fun h => (by cases h),fun h => by cases h.1⟩
  | get k =>
    rw [earlier,seq_iff]
    constructor
    · rintro ⟨_,read,test⟩
      cases (field_iff vis).mp read
      exact ensure_iff.mp test
    · exact fun h => ⟨_,(field_iff vis).mpr rfl,ensure_iff.mpr h⟩

theorem later_iff (vis : Visible w j p.bag x) :
    Flow.Runs sys (later p j x step) w () t ↔
      step.check p.plan.kind (p.bag.lookup p.reply) = .next ∧ w = t := by
  cases step with
  | validate => exact ensure_iff.trans (and_congr_left' (Iff.of_eq decide_eq_true_eq))
  | get k =>
    simp only [later,seq_iff]
    constructor
    · rintro ⟨_,read,test⟩
      cases (field_iff vis).mp read
      exact (ensure_iff.trans (and_congr_left' (Iff.of_eq decide_eq_true_eq))).mp test
    · exact fun h => ⟨_,(field_iff vis).mpr rfl,ensure_iff.mpr ⟨decide_eq_true h.1,h.2⟩⟩

def beforeReads (p : TemporalStringOption.Program) (j : ObjectId) (x : V)
    (steps : List Step) : Code S Unit :=
  Flow.Series.compile (earlier p j x) steps

def afterReads (p : TemporalStringOption.Program) (j : ObjectId) (x : V)
    (steps : List Step) : Code S Unit :=
  Flow.Series.compile (later p j x) steps

theorem before_iff (vis : Visible w j p.bag x) :
    Flow.Runs sys (beforeReads p j x steps) w () t ↔
      Before p.bag s p.reply p.plan.kind steps ∧ w = t := by
  induction steps with
  | nil =>
    rw [beforeReads,Flow.Series.empty]
    exact (and_iff_right Before.nil).symm
  | cons k ks ih =>
    rw [beforeReads,Flow.Series.cons]
    constructor
    · rintro ⟨_,read,body⟩
      obtain ⟨ok,rfl⟩ := (earlier_iff vis).mp read
      obtain ⟨rest,eq⟩ := ih.mp body
      cases k with
      | validate => cases ok
      | get key =>
        obtain ⟨ne,yes⟩ := of_decide_eq_true ok
        exact ⟨.cons (seen _ _ _ _ _) ne yes rest,eq⟩
    · rintro ⟨h,eq⟩
      cases h with
      | cons _ ne valid rest =>
        exact ⟨_,(earlier_iff vis).mpr ⟨decide_eq_true ⟨ne,valid⟩,rfl⟩,ih.mpr ⟨rest,eq⟩⟩

theorem after_iff (vis : Visible w j p.bag x) :
    Flow.Runs sys (afterReads p j x steps) w () t ↔
      After p.bag p.reply p.plan.kind steps ∧ w = t := by
  induction steps with
  | nil =>
    rw [afterReads,Flow.Series.empty]
    exact (and_iff_right After.nil).symm
  | cons k ks ih =>
    rw [afterReads,Flow.Series.cons]
    constructor
    · rintro ⟨_,read,body⟩
      obtain ⟨ok,rfl⟩ := (later_iff vis).mp read
      obtain ⟨rest,eq⟩ := ih.mp body
      cases k with
      | validate => exact ⟨.validate ok rest,eq⟩
      | get => exact ⟨.get (seen _ _ _ _ _) ok rest,eq⟩
    · rintro ⟨h,eq⟩
      cases h with
      | get _ valid rest | validate valid rest =>
        exact ⟨_,(later_iff vis).mpr ⟨valid,rfl⟩,ih.mpr ⟨rest,eq⟩⟩

end JsProof.Test262.TemporalStringOptionComposition

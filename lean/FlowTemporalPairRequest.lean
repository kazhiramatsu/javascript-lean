import FlowTemporalPairISO

/-!
The weeks form allocates a largestUnit bag. Other forms omit the
argument. On the default path, each field must advance with no value.
On the explicit path, options are read from the actual receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPairComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalMatrix (Entry)
open TemporalPair (Sample Row Slot)
variable {x y : Sample} {q : Row} {s : Slot} {p : TemporalPair.Program}
  {outer : Env} {tag : Option Civil.System} {week first ym : Bool}
  {n k id : ObjectId} {vs : List V} {ks : List Key}

open TemporalPair (weekName Request Missing Accepted rest)
open TemporalDistance (request)
open Difference (defaultUnit granularity)

def arguments (r : Host) (week : Bool) : Plan S :=
  if week then capture fun w _ =>
    before (fun _ _ => w.heap.node w.heap.nodes.length = none) <|
    after (push (request.bag r.base weekName) w.heap.nodes.length) fun t _ =>
      t.heap.node w.heap.nodes.length = some (request.bag r.base weekName) ∧
        t.internal w.heap.nodes.length = none
  else check fun w _ => rest w false = []

theorem arguments_iff :
    Pass (arguments r week) w a t b ↔
    Request r w week ∧ t = TemporalPair.prepare r w week ∧ b = a := by
  cases week with
  | false =>
    rw [arguments,ite_eq_right Bool.false_ne_true,check_iff]
    exact ⟨fun ⟨rest,eq⟩ => ⟨⟨rfl,rest⟩,eq⟩,fun ⟨h,eq⟩ => ⟨h.2,eq⟩⟩
  | true =>
    rw [arguments,ite_eq_left rfl,capture_iff,before_iff,after_iff,push_iff]
    constructor
    · rintro ⟨fresh,⟨_,rfl,rfl⟩,held⟩
      exact ⟨⟨fresh,held⟩,rfl,rfl⟩
    · rintro ⟨⟨fresh,held⟩,rfl,rfl⟩
      exact ⟨fresh,⟨rfl,rfl,rfl⟩,held⟩

def absent (s : Options.Step) : Plan S :=
  check fun _ _ => s.check .difference (fun _ => none) = .next

theorem absent_iff {steps : List Options.Step} :
    Pass (series absent steps) w a t b ↔
    steps.all (fun s => decide (s.check .difference (fun _ => none) = .next)) = true ∧
    t = w ∧ b = a := by
  induction steps generalizing w a with
  | nil => exact skip_iff.trans ⟨fun h => ⟨rfl,h⟩,And.right⟩
  | cons s ss ih =>
    rw [series,seq_iff,List.all_cons,Bool.and_eq_true_iff,decide_eq_true_eq]
    constructor
    · rintro ⟨m,h,step,rest⟩
      obtain ⟨ok,rfl,rfl⟩ := check_iff.mp step
      obtain ⟨valid,eq⟩ := ih.mp rest
      exact ⟨⟨ok,valid⟩,eq⟩
    · rintro ⟨⟨ok,valid⟩,eq⟩
      exact ⟨w,a,check_iff.mpr ⟨ok,rfl,rfl⟩,ih.mpr ⟨valid,eq⟩⟩

def options (kind : CalendarYear.Kind) (week : Bool) (i : ObjectId) : Plan S :=
  if week then TemporalMatrixComposition.options i kind.family weekName (granularity kind true)
  else choose fun steps =>
    before (fun _ _ => Options.readOrder .difference kind.family = some steps) <|
    after (series absent steps) fun _ _ => defaultUnit kind = (if kind = .zoned then .hour else .day)

theorem options_iff {kind : CalendarYear.Kind} :
    Pass (options kind week w.heap.nodes.length) u a t b ↔
      Accepted kind w u week ∧ u = t ∧ b = a := by
  cases week with
  | true => exact TemporalMatrixComposition.options_iff
  | false =>
    rw [options,ite_eq_right Bool.false_ne_true,choose_iff]
    constructor
    · rintro ⟨steps,h⟩
      rw [before_iff,after_iff,absent_iff] at h
      obtain ⟨order,⟨seen,rfl,rfl⟩,deflt⟩ := h
      exact ⟨⟨steps,order,seen,deflt⟩,rfl,rfl⟩
    · rintro ⟨⟨steps,order,seen,deflt⟩,rfl,rfl⟩
      exact ⟨steps,before_iff.mpr ⟨order,after_iff.mpr ⟨absent_iff.mpr ⟨seen,rfl,rfl⟩,deflt⟩⟩⟩

end JsProof.Test262.TemporalPairComposition

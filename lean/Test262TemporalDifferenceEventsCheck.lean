import Test262TemporalDifferenceEventsRead

/-!
Compute both differences, including the arithmetic and the object
payload of a discarded result. For an optional identical-input call
require equal payloads and a zero duration in addition to the same
option trace. No early branch can bypass the option reads.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDifferenceEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)
open Options (Measure Field)
open Carry (Params Config)
open TemporalDisplayEvents (reads)

def computed (p : Program) (a : Payload) (cfg : Params) (q : Operand) (equal : Bool) :=
  (convertOther p.site.family p.early q).any fun b =>
    (amount p.since cfg a b).any fun d =>
      !equal || decide (a = b ∧ d = ({} : Duration))

def check (p : Program) :=
  p.site.target.admitted && p.input.evaluate.any fun a =>
    (resolve p.site.family p.options p.later).any fun cfg =>
      computed p a cfg p.first false && match p.second with
        | none => true
        | some q => computed p a cfg q true

structure Report (p : Program) (a : Payload) (cfg : Params) (q : Operand) (equal : Bool) : Prop where
  made : ∃ b d, Other p.site.family p.early q b ∧ Difference p.since cfg a b d ∧
    (equal = true → a = b ∧ d = ({} : Duration))

structure Evaluation (p : Program) (a : Payload) (cfg : Params) : Prop where
  listed : p.site.target.Listed
  input : p.input.evaluate = some a
  valid : p.input.Valid a
  reads : Resolved p.site.family p.options p.later cfg
  first : Report p a cfg p.first false
  identical : ∀ q, p.second = some q → Report p a cfg q true

variable {p : Program} {a : Payload} {cfg : Params} {q : Operand} {equal : Bool}

theorem report (h : computed p a cfg q equal = true) : Report p a cfg q equal := by
  unfold computed at h
  cases hit : convertOther p.site.family p.early q with
  | none => rw [hit] at h; cases h
  | some b =>
    rw [hit] at h
    dsimp only [Option.any] at h
    cases done : amount p.since cfg a b with
    | none => rw [done] at h; cases h
    | some d =>
      rw [done] at h
      refine ⟨_,_,other hit,calculated done,?_⟩
      intro eq
      rw [eq] at h
      exact of_decide_eq_true h

theorem evaluated (ok : check p = true) : ∃ a cfg, Evaluation p a cfg := by
  rw [check,Bool.and_eq_true] at ok
  obtain ⟨target,h⟩ := ok
  cases hit : p.input.evaluate with
  | none => rw [hit] at h; cases h
  | some a =>
    rw [hit] at h
    dsimp only [Option.any] at h
    cases opts : resolve p.site.family p.options p.later with
    | none => rw [opts] at h; cases h
    | some cfg =>
      rw [opts] at h
      dsimp only [Option.any] at h
      rw [Bool.and_eq_true] at h
      refine ⟨_,_,TemporalBuiltin.listed target,hit,TemporalConstruct.valid hit,
        resolved opts,report h.1,?_⟩
      intro q eq
      have tail := h.2
      rw [eq] at tail
      exact report tail

end JsProof.Test262.TemporalDifferenceEvents

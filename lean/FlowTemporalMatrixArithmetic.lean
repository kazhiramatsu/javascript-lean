import FlowTemporalMatrixCopy

/-!
Validate the chosen calendar distance, its sign and the inverse shift.
The original relation exposes a Between witness. We do not strengthen
that contract to uniqueness of the calendar decomposition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrixComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host)
open TemporalMatrix (Entry Case Row Slot Message)
open TopLevel (Env)
open TemporalDense
variable {S α β : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {k : Nat} {v : V} {vs xs ys acc : List V}
  {r : Host} {strict : Bool} {c : Context} {p : TemporalMatrix.Program}
  {e f g : Env} {s : Slot} {msg : Message} {target : Object}

open Options (Measure)
variable {left right : DateValue} {d : Shift.Amount} {unit : Measure} {sub : Bool}

def recover (p : Params) (left right : DateValue) (d : Shift.Amount) (sub : Bool) : Plan S :=
  before (fun _ _ => Shift.Valid p.system p.kind left) <|
    before (fun _ _ => d.allowed p.kind = true) <|
      check fun _ _ => Shift.Outcome p.system p.kind left (d.orient sub) false (.normal right)

theorem recover_iff {p : Params} :
    Pass (recover p left right d sub) w a t b ↔
      Shift.Applied p.system p.kind left d sub false (.normal right) ∧ t = w ∧ b = a := by
  rw [recover,before_iff,before_iff,check_iff]
  exact ⟨fun ⟨valid,allowed,out,eq⟩ => ⟨⟨valid,allowed,out⟩,eq⟩,
    fun ⟨ok,eq⟩ => ⟨ok.input,ok.amount,ok.result,eq⟩⟩

def distance (c : Context) (left right : DateValue) (unit : Measure) (d : Shift.Amount) : Plan S :=
  before (fun _ _ => Shift.Valid c.p.system c.p.kind left) <|
  before (fun _ _ => Shift.Valid c.p.system c.p.kind right) <|
  before (fun _ _ => Difference.admitted c.p.kind unit = true) <|
  choose fun unsigned =>
    before (fun _ _ => Difference.Between c.p.system left right unit unsigned) <|
    after (recover c.p left right unsigned false)
      fun _ _ => d = unsigned.orient c.sub ∧ d.allowed c.p.kind = true

theorem distance_iff :
    Pass (distance c left right unit d) w a t b ↔
      Difference.Result c.p.system c.p.kind c.sub left right unit d ∧ t = w ∧ b = a := by
  rw [distance,before_iff,before_iff,before_iff,choose_iff]
  constructor
  · rintro ⟨va,vb,measure,q,h⟩
    obtain ⟨between,after⟩ := before_iff.mp h
    obtain ⟨step,sign,valid⟩ := after_iff.mp after
    obtain ⟨back,eq⟩ := recover_iff.mp step
    exact ⟨⟨va,vb,measure,valid,q,between,back,sign⟩,eq⟩
  · rintro ⟨⟨va,vb,measure,valid,q,between,back,sign⟩,eq⟩
    exact ⟨va,vb,measure,q,before_iff.mpr ⟨between,
      after_iff.mpr ⟨recover_iff.mpr ⟨back,eq⟩,sign,valid⟩⟩⟩

end JsProof.Test262.TemporalMatrixComposition

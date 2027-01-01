import FlowTemporalWithReturn

/-!
Reconstruct the chosen calendar month and its width from the
source fields. The rejecting branch witnesses a missing leap month
or day overflow. The other branch uses the selected month and the
bounded day before resolving the new date.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWith
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At OptionAt put)
open TopLevel (Env)
open TemporalDense
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j id opt : ObjectId} {v z : DateValue} {r : TemporalMerge.Realm}
  {strict reject : Bool} {p : Params} {e f g : Env}
  {target : Object} {fields : Fields} {args : List V} {exp : TemporalMerge.Expected}

variable {edit : Update} {x : Selection} {rest : Plan S}

theorem selected_iff :
    fields.select p.system p.kind = some x ↔ Selected fields p.system p.kind x := by
  refine ⟨selected,fun h => ?_⟩
  exact Assign.bind_some_iff.mpr ⟨_,h.year,Assign.bind_some_iff.mpr
    ⟨_,h.provider,Assign.bind_some_iff.mpr ⟨_,h.requested,Assign.bind_some_iff.mpr
      ⟨_,h.code,Assign.bind_some_iff.mpr ⟨_,h.ordinal,Assign.bind_some_iff.mpr
        ⟨_,h.day,Assign.bind_some_iff.mpr ⟨_,h.width,rfl⟩⟩⟩⟩⟩⟩⟩

def select (p : Params) (v : DateValue) (edit : Update)
    (body : Selection → Plan S) : Plan S :=
  before (fun _ _ => (edit.fields.prepare p.system.eras p.kind).supplied = true) <|
    before (fun _ _ => (edit.merged v p.system p.kind).incomplete p.system.eras p.kind = false) <|
    match (edit.merged v p.system p.kind).select p.system p.kind with
    | some x => body x
    | none => abort

theorem select_iff {body : Selection → Plan S} :
    Pass (select p v edit body) w a t b ↔
    (edit.fields.prepare p.system.eras p.kind).supplied = true ∧
    (edit.merged v p.system p.kind).incomplete p.system.eras p.kind = false ∧
    ∃ x, Selected (edit.merged v p.system p.kind) p.system p.kind x ∧ Pass (body x) w a t b := by
  rw [select,before_iff,before_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  cases eq : (edit.merged v p.system p.kind).select p.system p.kind with
  | none =>
    rw [abort_iff]
    exact ⟨False.elim,fun ⟨_,h,_⟩ => by
      have impossible := selected_iff.mpr h
      rw [eq] at impossible
      contradiction⟩
  | some x =>
    constructor
    · exact fun run => ⟨x,selected eq,run⟩
    · rintro ⟨y,h,run⟩
      have same := Option.some.inj (eq.symm.trans (selected_iff.mpr h))
      cases same
      exact run

def overflow (p : Params) (v : DateValue) (edit : Update) (rest : Plan S) : Plan S :=
  select p v edit fun x => before (fun _ _ => x.overflows = true) rest

theorem exceeds (h : Selected fields p.system p.kind x)
    (bad : (x.plan.ordinal x.requested = none ∧ p.system.common x.requested = some x.chosen) ∨
      x.width < x.day) : x.overflows = true := by
  refine decide_eq_true ?_
  rcases bad with missing | short
  · left
    intro same
    have ord := missing.1
    rw [same,h.ordinal] at ord
    contradiction
  · exact .inr short

theorem overflow_iff :
    Pass (overflow p v edit rest) w a t b ↔
      Applied edit v p.system p.kind true .rangeError ∧ Pass rest w a t b := by
  rw [overflow,select_iff]
  constructor
  · rintro ⟨sup,complete,x,h,run⟩
    obtain ⟨over,passed⟩ := before_iff.mp run
    exact ⟨⟨sup,complete,.rejected h ((Selection.tooLarge over).elim
      (fun n => .inl (h.missing n)) Or.inr)⟩,passed⟩
  · rintro ⟨⟨sup,complete,result⟩,passed⟩
    cases result with
    | @rejected x h bad =>
      exact ⟨sup,complete,x,h,before_iff.mpr ⟨exceeds h bad,passed⟩⟩

end JsProof.Test262.TemporalWith

import FlowTemporalWithReturn

/-!
The merge branch shared by the change scripts and the chain.
Either no fields were supplied, or the merge leaves an incomplete
record. In both situations the branch stops before a new date is
proposed. Successful changes resolve fields on the merged record.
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

variable {rest : Plan S}

def merged (p : Params) (v : DateValue) (fields : Fields) : Fields :=
  (v.fields p.kind).merge p.system.eras (fields.prepare p.system.eras p.kind)

def supplied (p : Params) (x : Fields) :=
  (x.prepare p.system.eras p.kind).supplied

def missing (p : Params) (v : DateValue) (x : Fields) :=
  (merged p v x).incomplete p.system.eras p.kind

def fault (p : Params) (v : DateValue) (x : Fields) :=
  !supplied p x || missing p v x

theorem fault_iff :
    fault p v fields = true ↔ Changed v p.system p.kind fields .typeError := by
  constructor
  · intro h
    cases present : supplied p fields with
    | false => exact .noFields present
    | true =>
      rw [fault,present] at h
      exact .missing present h
  · intro h
    cases h with
    | noFields absent =>
      change supplied p fields = false at absent
      rw [fault,absent]
      rfl
    | missing present bad =>
      change missing p v fields = true at bad
      rw [fault,bad,Bool.or_true]

def change (p : Params) (v : DateValue) (fields : Fields) (z : DateValue)
    (rest : Plan S) : Plan S :=
  before (fun _ _ => supplied p fields = true) <|
    before (fun _ _ => missing p v fields = false) <|
      resolveDate p (merged p v fields) z rest

theorem change_iff :
    Pass (change p v fields z rest) w a t b ↔
      Changed v p.system p.kind fields (.normal z) ∧ Pass rest w a t b := by
  rw [change,before_iff,before_iff,resolveDate_iff]
  constructor
  · rintro ⟨yes,complete,built,ran⟩
    exact ⟨.returned yes complete built,ran⟩
  · rintro ⟨h,ran⟩
    cases h with | returned yes complete built => exact ⟨yes,complete,built,ran⟩

theorem change_determined (ok : Pass (change p v fields z rest) w a t b) :
    fault p v fields = false ∧ (merged p v fields).propose p.system p.kind = some z := by
  rw [change,before_iff,before_iff,resolveDate_iff] at ok
  rw [fault,ok.1,ok.2.1]
  exact ⟨rfl,proposed ok.2.2.1⟩

end JsProof.Test262.TemporalWith

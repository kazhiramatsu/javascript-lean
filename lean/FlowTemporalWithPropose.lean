import FlowTemporalBoundaryObserve
import FlowTemporalInvalidThrow

/-!
Shared field resolution for Temporal.from and Temporal.with scripts.
Reconstruct the unique date by resolving year, calendar data, month
and day. Checked source fields and ISO projection remain obligations
on that computed date. No expected assertion participates in proposal.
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

abbrev Plan := TemporalDense.Program

def resolveDate (p : Params) (x : Fields) (v : DateValue) (rest : Plan S) : Plan S :=
  before (fun _ _ => x.propose p.system p.kind = some v) <|
    before (fun _ _ => consistent x.year v.place.year = true) <|
    before (fun _ _ => consistent x.month v.place.month = true) <|
    before (fun _ _ => consistent x.monthCode (v.calendarYear.code v.place.month) = true) <|
    before (fun _ _ => Located v.place v.calendarYear p.kind (v.payload p.kind)) rest

theorem proposed (chosen : Resolved fields p.system p.kind v) :
    fields.propose p.system p.kind = some v :=
  Assign.bind_some_iff.mpr ⟨_,chosen.year,Assign.bind_some_iff.mpr
    ⟨_,chosen.provider,Assign.bind_some_iff.mpr
      ⟨_,chosen.ordinal,Assign.bind_some_iff.mpr ⟨_,chosen.day,rfl⟩⟩⟩⟩

theorem resolveDate_iff {rest : Plan S} :
    Pass (resolveDate p fields v rest) w a t b ↔
    Resolved fields p.system p.kind v ∧ Pass rest w a t b := by
  rw [resolveDate,before_iff,before_iff,before_iff,before_iff,before_iff]
  constructor
  · rintro ⟨hit,yr,mo,code,projection,ran⟩
    obtain ⟨_,year,more⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨_,provider,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨_,month,more⟩ := Assign.bind_some_iff.mp more
    obtain ⟨_,day,equal⟩ := Assign.bind_some_iff.mp more
    cases equal
    exact ⟨⟨year,provider,month,day,yr,mo,code,projection⟩,ran⟩
  · rintro ⟨good,ran⟩
    exact ⟨proposed good,good.arithmetic,good.month,good.code,good.projection,ran⟩

theorem resolved_unique (one : Resolved fields p.system p.kind v)
    (two : Resolved fields p.system p.kind z) : v = z :=
  Option.some.inj ((proposed one).symm.trans (proposed two))

end JsProof.Test262.TemporalWith

import Test262TemporalBoundaryFor

/-!
Duration literals use just the month argument, after the explicit
zero for years. The initial dates are checked under the actual
overflow policy. A rejection option must be an initialized object,
while an omitted second argument uses the default constraint.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundary
open Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params)
open Civil.Shift (Amount)


open Objects
open GeneratorMeta (key str V)
open TemporalMerge (Calendars At OptionAt Prepared origin prepare put)
open TemporalDay (Extension same grow)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TopLevel (Env)
open TemporalChain (Vars Write)

abbrev Factory (α S : Type) :=
  α → World S → Calendars → ObjectId → World S → Calendars → Prop
abbrev Slot (α S : Type) := α → World S → Calendars → ObjectId → Prop

def goodDuration (d : Amount) : Bool :=
  decide (d.years = 0 ∧ d.weeks = 0 ∧ d.days = 0) && d.duration.valid

def chosen (p : Params) (x : Start) :=
  (x.fields.prepare p.system.eras p.kind).regulate p.system p.kind x.reject

def goodStart (p : Params) (x : Start) : Bool :=
  match createDate p.system p.kind x.fields,chosen p x with
  | some v,some (.normal u) => decide (v = u ∧ v.place.day = 1)
  | _,_ => false

def durationAt (r : Host) : Slot Amount S := fun d w _ i => Span r d w i
def dateAt (r : Host) (p : Params) : Slot Start S := fun x w c i =>
  ∃ v, createDate p.system p.kind x.fields = some v ∧ At r.host p v w c i

def construct (strict : Bool) (r : Host) : Factory Amount S := fun d w c i t b =>
  TemporalBuiltin.Resolved strict w.heap r.root r.duration (.ctor "Duration") ∧
  d = {months:=d.months} ∧ NewSpan r d w i t ∧ b = c

inductive Policy (r : Host) (w : World S) (i opt : ObjectId) : Bool → List V → Prop where
  | omitted : Policy r w i opt false [.object i]
  | specified (h : OptionAt r.base w opt)
      (read : ∀ call, Get call w.heap opt (key "overflow") (.object opt) 1
        (.normal (str "reject"),w.heap)) : Policy r w i opt true [.object i,.object opt]

/-- The implicit ISO calendar is chosen by ToTemporalDate and its
    siblings on a missing calendar property. The ordinary Get reads
    undefined and there is no synthetic calendar key on the input. -/
def source (p : Params) (fields : Fields) : TemporalMerge.Source
  | .calendar => if p.system = .iso then none else origin p fields .calendar
  | k => origin p fields k

def fromDate (strict : Bool) (r : Host) (p : Params) (opt : ObjectId) : Factory Start S :=
  fun x w c j t b =>
    TemporalBuiltin.Resolved strict w.heap r.root r.factory p.factory ∧
    ∃ i u args v, Prepared r.base w (source p x.fields) i u ∧ Policy r u i opt x.reject args ∧
      createDate p.system p.kind x.fields = some v ∧ v.place.day = 1 ∧
      Regulated (x.fields.prepare p.system.eras p.kind) p.system p.kind x.reject (.normal v) ∧
      u.create r.prototype (v.payload p.kind) = some (j,t) ∧
      World.Created u r.prototype (v.payload p.kind) j t ∧ b = put c j p.system

variable {S : Type} {w t u : World S} {r : Host} {p : Params}
  {c b a : Calendars} {i j id : ObjectId} {v z out : DateValue} {d : Amount}
  {sub back : Bool}
variable {opt : ObjectId} {x : Start}

theorem constructed (strict : Bool) (live : Live r p w) (c : Calendars)
    (ok : goodDuration d) :
    ∃ i t b, construct strict r d w c i t b ∧ durationAt r d t b i ∧ Extension w c t b := by
  obtain ⟨shape,valid⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨i,t,new⟩ := newSpan r w (d := d) valid
  refine ⟨i,t,c,⟨(live.resolved strict false).2.1,?_,new,rfl⟩,new.span,same new.kept c⟩
  obtain ⟨years,weeks,days⟩ := of_decide_eq_true shape
  cases d
  simp only at years weeks days
  subst_vars
  rfl

theorem selected (ok : goodStart p x) :
    ∃ v, createDate p.system p.kind x.fields = some v ∧ v.place.day = 1 ∧
      Regulated (x.fields.prepare p.system.eras p.kind) p.system p.kind x.reject (.normal v) := by
  unfold goodStart at ok
  split at ok
  · next v u made ans =>
    obtain ⟨eq,first⟩ := of_decide_eq_true ok
    subst u
    exact ⟨v,made,first,regulate ans⟩
  · contradiction

theorem factory (strict : Bool) (live : Live r p w) (c : Calendars)
    (option : OptionAt r.base w opt) (ok : goodStart p x) :
    ∃ j t b, fromDate strict r p opt x w c j t b ∧ dateAt r p x t b j ∧ Extension w c t b := by
  obtain ⟨v,made,first,answer⟩ := selected ok
  have built := (Civil.created made).2
  obtain ⟨i,u,args⟩ := prepare live.fields.live.clean (source p x.fields)
  have policy := option.keep args.kept
  obtain ⟨j,t,value,new⟩ := World.created u r.prototype built.projection.valid
  have after := grow new.2.2.2.2.2.2 c p.system new.2.1
  have actual : ∃ xs, Policy r u i opt x.reject xs := by
    cases x.reject with
    | false => exact ⟨_,.omitted⟩
    | true => exact ⟨_,.specified policy policy.read⟩
  obtain ⟨xs,passing⟩ := actual
  exact ⟨j,t,put c j p.system,⟨live.fields.live.lookup strict,i,u,xs,v,args,passing,
    made,first,answer,value,new,rfl⟩,⟨v,made,TemporalMerge.allocated r.host c built new⟩,
    (same args.kept c).trans after⟩

end JsProof.Test262.TemporalBoundary

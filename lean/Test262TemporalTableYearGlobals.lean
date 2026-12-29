import Test262TemporalTableYearValue

/-!
Script declarations allocate two writable globals. Every iteration
assigns both of them. The block-scoped date name is uninitialized during
construction and disappears again at block exit.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.TemporalTable.Years
open Objects Objects.Temporal
open TemporalMonth (Global Declare year yearText read_at)
open TopLevel (Env globalWrite find)
open GeneratorMeta (key str)
open TemporalYear (bind)

def days := key "days"
def date := key "date"

def reserved (p : Program) (id : ObjectId) (o : Object) : Env :=
  let base := bind (bind ⟨o,[]⟩ "calendar" (str p.calendar.name)) "options" (.object id)
  bind base "sampleData" (.object (id+1))

def New (o : Object) :=
  o.extensible = true ∧ o.own year = none ∧ o.own days = none

structure Vars (p : Program) (id : ObjectId) (env : Env) : Prop where
  locals : env.locals = (reserved p id {}).locals
  key : Global env year
  value : Global env days

structure Fixed (strict : Bool) (p : Program) (id : ObjectId) (env : Env) : Prop where
  calendar : env.read (.script strict) (key "calendar") = some (str p.calendar.name)
  options : env.read (.script strict) (key "options") = some (.object id)
  table : env.read (.script strict) (key "sampleData") = some (.object (id+1))

variable {env : Env} {p : Program} {id : ObjectId}

theorem fixed (strict : Bool) (h : Vars p id env) : Fixed strict p id env := by
  constructor <;> unfold Env.read <;> rw [h.locals] <;> rfl

theorem declare (strict : Bool) (p : Program) (id : ObjectId) {o : Object} (fresh : New o) :
    let env := reserved p id o
    ∃ u v, Declare strict env year u ∧ Declare strict u days v ∧ Vars p id v := by
  let env := reserved p id o
  let u := globalWrite env year .undef
  let v := globalWrite u days .undef
  have y : find year env.locals = none := rfl
  have d : find days u.locals = none := rfl
  have miss : u.target.own days = none :=
    (Object.own_put_other _ (by decide : days ≠ year) _).trans fresh.2.2
  exact ⟨u,v,TopLevel.declare_script y fresh.2.1 fresh.1 strict,
    TopLevel.declare_script (env:=u) d miss fresh.1 strict,
    rfl,(Global.written (env:=env) y _).keep (by decide : year ≠ days) _,
    Global.written (env:=u) d _⟩

structure Head (strict : Bool) (a : Row) (env out : Env) : Prop where
  assigns : ∃ u, env.assign (.script strict) year (yearText a.year) = some u ∧
    u.assign (.script strict) days a.value = some out
  yearRead : out.read (.script strict) year = some (yearText a.year)
  dayRead : out.read (.script strict) days = some a.value

theorem head (strict : Bool) (h : Vars p id env) (a : Row) :
    ∃ out, Head strict a env out ∧ Vars p id out := by
  let first := globalWrite env year (yearText a.year)
  let out := globalWrite first days a.value
  have d : Global first days := h.value.keep (by decide : days ≠ year) _
  have node : out.target.own year = some (TopLevel.varProperty (yearText a.year)) :=
    (Object.own_put_other _ (by decide : year ≠ days) _).trans (Object.own_put ..)
  exact ⟨out,⟨⟨first,h.key.assign strict _,d.assign strict _⟩,
    read_at (env:=out) strict h.key.1 node,read_at (env:=out) strict d.1 (Object.own_put ..)⟩,
    h.locals,⟨h.key.1,_,node⟩,Global.written (env:=first) d.1 _⟩

structure Binding (strict : Bool) (p : Program) (a : Row) (env : Env) (i : ObjectId)
    (before after : Env) : Prop where
  declare : env.declare (.script strict) date .constant = some before
  tdz : before.read (.script strict) date = none
  year : before.read (.script strict) TemporalMonth.year = some (yearText a.year)
  tag : before.read (.script strict) (key "calendar") = some (str p.calendar.name)
  store : before.initialize date (.object i) = some after
  receiver : after.read (.script strict) date = some (.object i)
  expected : after.read (.script strict) days = some a.value
  message : after.read (.script strict) TemporalMonth.year = some (yearText a.year)
  exit : TemporalMonth.leave env after = env

theorem binding {base : Env} {a : Row} {strict : Bool}
    (h : Vars p id env) (bound : Head strict a base env) (i : ObjectId) :
    ∃ u v, Binding strict p a env i u v := by
  let u := env.push date TopLevel.Kind.constant.initial
  let v := u.push date ⟨some (.object i),false⟩
  have empty : find date env.locals = none := by rw [h.locals];rfl
  refine ⟨u,v,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · unfold Env.declare
    rw [empty]; rfl
  · rfl
  · exact bound.yearRead
  · exact (fixed strict h).calendar
  · rfl
  · rfl
  · exact bound.dayRead
  · exact bound.yearRead

end JsProof.Test262.TemporalTable.Years

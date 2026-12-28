import Test262TemporalMonthLoop

/-!
Identify the lexical constants and the fresh global var properties.
The values shown for the constants are those after initialization.
The computed-key version gives year a lexical binding on each turn.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.TemporalMonth
open Objects Objects.Temporal Objects.Temporal.CalendarYear
open GeneratorMeta (key str)
open ArrayCallback (indexValue)
open TopLevel (Env find varProperty globalWrite)
open TemporalYear (bind)

def year := key "year"
def month := key "month"
def days := key "daysInMonth"

def Global (env : Env) (k : Key) :=
  find k env.locals = none ∧ ∃ old, env.target.own k = some (varProperty old)

structure Vars (p : Program) (env : Env) : Prop where
  counter : Global env month
  named : p.source ≠ .computed → Global env year
  values : p.source = .entries → Global env days

def New (o : Object) := o.extensible = true ∧ o.own month = none ∧
  o.own year = none ∧ o.own days = none

def reserved (p : Program) (o : Object) (id : ObjectId) : Env :=
  let shared := bind (bind ⟨o,[]⟩ "calendar" (str p.calendar.name)) "options" (.object id)
  let nums := bind (bind shared "leapYear" (indexValue p.a.year)) "commonYear" (indexValue p.b.year)
  match p.source with
  | .entries => bind shared "sampleYears" (.object (id+1))
  | .computed =>
    let a := bind nums "leapYearDaysInMonth" (.object (id+1))
    let b := bind a "commonYearDaysInMonth" (.object (id+2))
    bind b "daysInMonth" (.object (id+3))
  | .condition .. => nums

def Fixed (p : Program) (id : ObjectId) (env : Env) (strict : Bool) :=
  let read := fun x => env.read (.script strict) (key x)
  read "calendar" = some (str p.calendar.name) ∧ read "options" = some (.object id) ∧
  match p.source with
  | .entries => read "sampleYears" = some (.object (id+1))
  | .computed =>
    read "leapYear" = some (indexValue p.a.year) ∧
    read "commonYear" = some (indexValue p.b.year) ∧
    read "leapYearDaysInMonth" = some (.object (id+1)) ∧
    read "commonYearDaysInMonth" = some (.object (id+2)) ∧
    read "daysInMonth" = some (.object (id+3))
  | .condition .. => read "leapYear" = some (indexValue p.a.year) ∧
    read "commonYear" = some (indexValue p.b.year)

variable {p : Program} {env out : Env} {k q : Key} {v : Objects.Value}

theorem fixed (p : Program) (id : ObjectId) (o : Object) (strict : Bool) :
    Fixed p id (reserved p o id) strict ∧ (reserved p o id).target = o ∧
    find month (reserved p o id).locals = none ∧ find year (reserved p o id).locals = none ∧
    (p.source = .entries → find days (reserved p o id).locals = none) := by
  unfold Fixed reserved
  cases p.source with
  | entries => exact ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,fun _ => rfl⟩
  | condition _ _ _ _ => exact ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,by intro; contradiction⟩
  | computed => exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,by intro; contradiction⟩

theorem Global.keep (h : Global env k) (ne : k ≠ q) (v : Objects.Value) :
    Global (globalWrite env q v) k := by
  obtain ⟨absent,old,node⟩ := h
  exact ⟨absent,old,(Object.own_put_other _ ne _).trans node⟩

theorem Global.written (a : find k env.locals = none) (v : Objects.Value) :
    Global (globalWrite env k v) k := ⟨a,v,Object.own_put ..⟩

theorem Global.assign (h : Global env k) (strict : Bool) (v : Objects.Value) :
    env.assign (.script strict) k v = some (globalWrite env k v) := by
  obtain ⟨miss,old,node⟩ := h
  simp only [Env.assign,miss,node,varProperty]
  rfl

def Declare (strict : Bool) (env : Env) (k : Key) (out : Env) :=
  env.declare (.script strict) k .variable = some out

inductive Declarations (strict : Bool) (p : Program) (env : Env) (out : Env) : Prop where
  | entries {u z} : p.source = .entries → Declare strict env year u →
      Declare strict u days z → Declare strict z month out → Declarations strict p env out
  | computed : p.source = .computed → Declare strict env month out → Declarations strict p env out
  | simple {a b c d u} : p.source = .condition a b c d → Declare strict env year u →
      Declare strict u month out → Declarations strict p env out

theorem declare (p : Program) (id : ObjectId) {o : Object} (fresh : New o) (strict : Bool) :
    let env := reserved p o id
    ∃ out, Declarations strict p env out ∧ Vars p out ∧ out.locals = env.locals := by
  let env := reserved p o id
  obtain ⟨_,t,m,y,d⟩ := fixed p id o strict
  have ext : env.target.extensible = true := t.symm ▸ fresh.1
  have a : env.target.own month = none := by rw [show env.target = o from t];exact fresh.2.1
  have b : env.target.own year = none := by rw [show env.target = o from t];exact fresh.2.2.1
  have c : env.target.own days = none := by rw [show env.target = o from t];exact fresh.2.2.2
  let u := globalWrite env year .undef
  let z := globalWrite u days .undef
  have dy : Declare strict env year u := TopLevel.declare_script y b ext strict
  have am : u.target.own month = none := (Object.own_put_other _ (by decide : month ≠ year) _).trans a
  have ad : u.target.own days = none := (Object.own_put_other _ (by decide : days ≠ year) _).trans c
  cases src : p.source with
  | entries =>
    have dm : z.target.own month = none := (Object.own_put_other _ (by decide : month ≠ days) _).trans am
    exact ⟨globalWrite z month .undef,
      .entries src dy (TopLevel.declare_script (env:=u) (d src) ad ext strict)
        (TopLevel.declare_script (env:=z) m dm ext strict),
      ⟨Global.written (env:=z) m _,fun _ => ((Global.written y _).keep (by decide : year ≠ days) _).keep
        (by decide : year ≠ month) _,fun _ => (Global.written (env:=u) (d src) _).keep
        (by decide : days ≠ month) _⟩,rfl⟩
  | computed =>
    exact ⟨globalWrite env month .undef,.computed src (TopLevel.declare_script m a ext strict),
      ⟨Global.written m _,fun ne => False.elim (ne src),by intro h;rw [src] at h;contradiction⟩,rfl⟩
  | condition _ _ _ _ =>
    exact ⟨globalWrite u month .undef,.simple src dy (TopLevel.declare_script (env:=u) m am ext strict),
      ⟨Global.written (env:=u) m _,fun _ => (Global.written y _).keep (by decide : year ≠ month) _,
       by intro h;rw [src] at h;contradiction⟩,rfl⟩

end JsProof.Test262.TemporalMonth

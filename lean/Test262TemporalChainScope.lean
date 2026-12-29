import Test262TemporalChainVars

/-!
Hoisting and entry binding in a fresh Script. The name and result
properties persist across iterations. Each inCal binding is private to
the body and initialized before the first method lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalChain
open Objects.Temporal Objects.Temporal.Civil

open Objects
open GeneratorMeta (V key str ascii)
open TemporalMerge (Params Expected Calendars Live At put Prepared property origin allocated Observed)
open TemporalDay (Host Extension same grow)

open TopLevel (Env)
variable {keys : List Key} {e : Env}

def ready (p : Program) :=
  TemporalDay.unique (names p.changes) && check p

theorem key_member {a : Assertion} {xs : List Assertion} (h : a ∈ xs) :
    key a.edit.name ∈ xs.map (fun x => key x.edit.name) := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem named {k : Key} {xs : List Assertion} (h : k ∈ xs.map (fun x => key x.edit.name)) :
    ∃ a : Assertion, key a.edit.name = k := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    cases h with
    | head => exact ⟨a,rfl⟩
    | tail _ rest => exact ih rest

theorem free (xs : List Assertion) (p : Params) (i : ObjectId) :
    ∀ k ∈ names xs, TopLevel.find k (scope p i).locals = none ∧ (scope p i).target.own k = none := by
  intro k mem
  cases mem with
  | head => exact ⟨rfl,rfl⟩
  | tail _ rest =>
    cases rest with
    | head => exact ⟨rfl,rfl⟩
    | tail _ present =>
      obtain ⟨a,rfl⟩ := named present
      cases a.edit <;> exact ⟨rfl,rfl⟩

def Initialize (strict : Bool) (p : Params) (table : ObjectId) (e : Env) :=
  ∃ a b c : Env,
    (Env.mk {} []).declare (.script strict) (key "calendar") .constant = some a ∧
    a.declare (.script strict) (key "cases") .constant = some b ∧
    b.initialize (key "calendar") (str p.system.name) = some c ∧
    ∃ f, c.initialize (key "cases") (.object table) = some f ∧
      ∀ k, f.read (.script strict) k = e.read (.script strict) k

theorem initialized (strict : Bool) (p : Params) (table : ObjectId) :
    Initialize strict p table (scope p table) := by
  let a := (Env.mk {} []).push (key "calendar") ⟨none,false⟩
  let b := a.push (key "cases") ⟨none,false⟩
  let c := b.push (key "calendar") ⟨some (str p.system.name),false⟩
  let f := c.push (key "cases") ⟨some (.object table),false⟩
  refine ⟨a,b,c,?_,?_,rfl,f,rfl,?_⟩
  · cases strict <;> rfl
  · cases strict <;> rfl
  intro k
  by_cases cal : key "calendar" = k
  · subst k; rfl
  by_cases dat : key "cases" = k
  · subst k; rfl
  simp only [Env.read,scope,f,c,b,a,Env.push,TopLevel.find,ite_eq_right cal,ite_eq_right dat]

def Bind (strict : Bool) (e : Env) (i : ObjectId) :=
  ∃ f a : Env, e.declare (.script strict) (key "inCal") .constant = some f ∧
    f.initialize (key "inCal") (.object i) = some a ∧
    a.read (.script strict) (key "inCal") = some (.object i) ∧
    ∀ x, a.assign (.script strict) (key "inCal") x = none

theorem bind (strict : Bool) (p : Params) (table i : ObjectId)
    (loc : e.locals = (scope p table).locals) : Bind strict e i := by
  have free : TopLevel.find (key "inCal") e.locals = none := by rw [loc]; rfl
  let k := key "inCal"
  let f := e.push k ⟨none,false⟩
  refine ⟨f,f.push k ⟨some (.object i),false⟩,?_,TopLevel.initialize_head ..,
    TopLevel.read_head ..,fun x => TopLevel.immutable ..⟩
  simp only [Env.declare,free]
  cases strict <;> rfl

def Entry (strict : Bool) (e : Env) (name : String) (ref : ObjectId) (f : Env) :=
  ∃ a, Write strict e (key "name") (str name) a ∧
    Write strict a (key "result") (.object ref) f ∧
    f.read (.script strict) (key "name") = some (str name)

theorem entry (strict : Bool) (name : String) (ref : ObjectId) (vars : Vars (key "name" :: key "result" :: keys) e) :
    ∃ f, Entry strict e name ref f ∧ Vars (key "name" :: key "result" :: keys) f ∧ f.locals = e.locals := by
  obtain ⟨z,first,more⟩ := write strict (str name) vars (.head _)
  obtain ⟨f,last,kept⟩ := write strict (.object ref) more (.tail _ (.head _))
  have absent := (vars _ (.head _)).1
  have source := first.read
  simp only [Env.read,first.locals,absent] at source
  have final : f.read (.script strict) (key "name") = some (str name) := by
    simp only [Env.read,last.locals,first.locals,absent,last.other _ (by decide : key "name" ≠ key "result")]
    exact source
  exact ⟨f,⟨z,first,last,final⟩,kept,last.locals.trans first.locals⟩

end JsProof.Test262.TemporalChain

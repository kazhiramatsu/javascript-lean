import Test262TemporalChainStep
import ObjectGlobalBindingRules

/-!
The for-var bindings and intermediate results are writable Script
properties. Declare them once and preserve every other cell on writes.
The calendar and the input table live in immutable lexical cells.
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

open TopLevel (Env varProperty globalWrite)

def names (xs : List Assertion) : List Key :=
  key "name" :: key "result" :: xs.map (fun x => key x.edit.name)

def scope (p : Params) (table : ObjectId) : Env :=
  ⟨{},[(key "calendar",⟨some (str p.system.name),false⟩),(key "cases",⟨some (.object table),false⟩)]⟩

def Global (e : Env) (k : Key) :=
  TopLevel.find k e.locals = none ∧ ∃ v, e.target.own k = some (varProperty v)

def Vars (ks : List Key) (e : Env) := ∀ k ∈ ks, Global e k

inductive Declare (strict : Bool) : Env → List Key → Env → Prop where
  | done : Declare strict e [] e
  | more : e.declare (.script strict) k .variable = some f →
      Declare strict f ks z → Declare strict e (k::ks) z

structure Write (strict : Bool) (e : Env) (k : Key) (v : V) (z : Env) : Prop where
  assign : e.assign (.script strict) k v = some z
  read : z.read (.script strict) k = some v
  locals : z.locals = e.locals
  other : ∀ q, q ≠ k → z.target.own q = e.target.own q

variable {ks : List Key} {k : Key} {e : Env}

theorem Global.keep (v : V) {q : Key} (h : Global e q) :
    Global (globalWrite e k v) q := by
  refine ⟨h.1,?_⟩
  by_cases eq : q = k
  · subst q
    exact ⟨_,Object.own_put ..⟩
  · obtain ⟨u,g⟩ := h.2
    exact ⟨u,(Object.own_put_other _ eq _).trans g⟩

theorem write (strict : Bool) (v : V) (vars : Vars ks e) (ok : k ∈ ks) :
    ∃ z, Write strict e k v z ∧ Vars ks z := by
  obtain ⟨miss,u,hit⟩ := vars k ok
  refine ⟨globalWrite e k v,⟨?_,TopLevel.read_script miss strict v,rfl,fun q ne =>
    Object.own_put_other _ ne _⟩,fun q h => (vars q h).keep v⟩
  simp only [Env.assign,miss,hit,varProperty]
  rfl

theorem declare (strict : Bool) (unique : TemporalDay.unique ks) (ext : e.target.extensible)
    (new : ∀ k ∈ ks, TopLevel.find k e.locals = none ∧ e.target.own k = none) :
    ∃ z, Declare strict e ks z ∧ Vars ks z ∧ z.locals = e.locals ∧
      ∀ q, Global e q → Global z q := by
  induction ks generalizing e with
  | nil => exact ⟨e,.done,(fun _ h => nomatch h),rfl,fun _ h => h⟩
  | cons k ks ih =>
    obtain ⟨notin,more⟩ := Bool.and_eq_true_iff.mp unique
    have sep : k ∉ ks := of_decide_eq_true notin
    obtain ⟨a,b⟩ := new k (.head _)
    let f := globalWrite e k .undef
    have ok : ∀ q ∈ ks, TopLevel.find q f.locals = none ∧ f.target.own q = none := by
      intro q h
      have different : q ≠ k := fun eq => sep (eq ▸ h)
      have n := new q (.tail _ h)
      exact ⟨n.1,(Object.own_put_other _ different _).trans n.2⟩
    obtain ⟨z,later,rest,sameLocals,kept⟩ := ih (e := f) more ext ok
    refine ⟨z,.more (TopLevel.declare_script a b ext strict) later,?_,sameLocals,
      fun q h => kept q (h.keep _)⟩
    intro q h
    cases h with
    | head => exact kept k ⟨a,_,Object.own_put ..⟩
    | tail _ h => exact rest q h

end JsProof.Test262.TemporalChain

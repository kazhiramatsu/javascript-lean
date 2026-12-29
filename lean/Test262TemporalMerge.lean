import Test262TemporalMergeRun
import ObjectGlobalBinding

/-!
Link the original Script to creation and all of its assertions in both
modes. Allocate both lexical constants in a fresh Script environment.
There is a concrete model of the intrinsic preconditions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalMerge
open Objects.Temporal Objects.Temporal.Civil

open Objects
open GeneratorMeta (key)

def Bindings (strict : Bool) (o : Object) (name : String) (opt id : ObjectId) :=
  let g := TopLevel.Goal.script strict
  ∃ a b c d : TopLevel.Env,
    (TopLevel.Env.mk o []).declare g (key "options") .constant = some a ∧
    a.declare g (key name) .constant = some b ∧
    b.initialize (key "options") (.object opt) = some c ∧
    c.read g (key "options") = some (.object opt) ∧ c.read g (key name) = none ∧
    c.initialize (key name) (.object id) = some d ∧
    d.read g (key "options") = some (.object opt) ∧ d.read g (key name) = some (.object id) ∧
    d.target = o ∧ ∀ v, d.assign g (key "options") v = none ∧ d.assign g (key name) v = none

theorem bindings (strict : Bool) (o : Object) {name : String} (opt id : ObjectId)
    (h : name = "instance" ∨ name = "lastDayOfShowa") : Bindings strict o name opt id := by
  let a := (TopLevel.Env.mk o []).push (key "options") TopLevel.Kind.constant.initial
  let b := a.push (key name) TopLevel.Kind.constant.initial
  let c := b.push (key "options") ⟨some (.object opt),false⟩
  let d := c.push (key name) ⟨some (.object id),false⟩
  refine ⟨a,b,c,d,?_⟩
  rcases h with rfl | rfl <;>
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩

def check (p : Program) : Bool :=
  decide (p.receiver = "instance" ∨ p.receiver = "lastDayOfShowa") &&
    match createDate p.system p.kind p.input with
    | none => false
    | some v => p.initial.ok p.params v && all p.params v p.trials

structure Verified (strict : Bool) (p : Program) : Prop where
  factory : p.params.factory.Listed
  method : p.params.site.target.Listed
  possible : Live Example.realm p.params (Example.world p.params)
  execute : ∀ (S : Type) (w : World S) (store : Calendars) (r : Realm) (global : Object),
    Live r p.params w → ∃ id opt v t u later, Bindings strict global p.receiver opt id ∧
    Initial strict r p v w store id opt t ∧
    Runs r p.params v id opt t (put store id p.system) p.trials u later ∧
    w.extendsHeap u ∧ Ready r p.params v id opt u later

theorem known (k : CalendarYear.Kind) :
    (TemporalBuiltin.Target.method k.family.name false "from").admitted = true ∧
    (TemporalBuiltin.Target.method k.family.name true "with").admitted = true := by
  cases k <;> exact ⟨rfl,rfl⟩

theorem verified {p : Program} (ok : check p) (strict : Bool) : Verified strict p := by
  refine ⟨TemporalBuiltin.listed (known p.kind).1,
    TemporalBuiltin.listed (known p.kind).2,Example.live p.params,?_⟩
  intro S w store r global live
  unfold check at ok
  obtain ⟨name,run⟩ := Bool.and_eq_true_iff.mp ok
  cases h : createDate p.system p.kind p.input with
  | none => rw [h] at run; contradiction
  | some v =>
    rw [h] at run
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp run
    obtain ⟨id,opt,t,start⟩ := initial (p := p) strict live store h one
    obtain ⟨u,later,steps,kept,last⟩ := runs start.ready rest
    exact ⟨id,opt,v,t,u,later,bindings strict global opt id (of_decide_eq_true name),
      start,steps,World.append start.kept kept,last⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (raw : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ raw comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalMerge

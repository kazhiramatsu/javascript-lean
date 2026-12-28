import Test262IteratorReentryLaws

/-!
The outer declaration saves the first result. The Script checks
the nested and outer values then takes a further step. Comparisons
on entry pairs read actual array properties.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorReentry
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum)
open Iteration
open Indexed (Cursor)
open IteratorObjects (iteratorKey nextKey accepts)
open IteratorResult (doneKey valueKey)
open IteratorPlan (staticRead)
open StringScripts (World proto getter)
open BoxedBrand (link)
open IteratorIndexed (Method Level Engine State initial layout base invoke request inherited)
open KeyedTable.Read (number)

def expected (w : Level) (v : V) (e : Expectation) : Bool :=
  match e.project,v with
  | none,x => decide (x = .primitive e.value)
  | some n,.object i => decide (staticRead w.heap i (Assign.indexKey n) = some (.primitive e.value))
  | _,_ => false

def boundName (w : Level) (x : String) (e : Expectation) : Bool :=
  (w.heap.extra.read x).any (fun v => expected w v e)

def pull (c : Context) (w : Level) : Option (V × Level) := do
  guard (sameReceiver c w)
  let (.normal j,t) ← request (live c) (active c w) c.iterator | none
  return (← staticRead t.heap j valueKey,t)

def Pulled (c : Context) (w : Level) (v : V) (t : Level) : Prop :=
  sameReceiver c w = true ∧
  ∃ j, request (live c) (active c w) c.iterator = some (.normal j,t) ∧
    staticRead t.heap j valueKey = some v

theorem pull_iff {c w v t} : pull c w = some (v,t) ↔ Pulled c w v t := by
  constructor
  · intro ok
    obtain ⟨_,yes,rest⟩ := unpack ok
    obtain ⟨⟨exit,_⟩,ran,rest⟩ := unpack rest
    cases exit with
    | normal =>
      obtain ⟨_,value,eq⟩ := unpack rest
      cases eq
      exact ⟨guarded yes,_,ran,value⟩
    | _ => cases rest
  · rintro ⟨yes,_,ran,read⟩
    rw [pull,yes,ran]
    dsimp only [guard,Bind.bind,Option.bind,Pure.pure]
    rw [read]
    rfl

theorem Pulled.stepped {c w v t} (ok : Pulled c w v t) :
    inherited w c.iterator = true ∧
    ∃ j, Indexed.Step (live c) w (j,t) ∧
      Get getter t.heap j valueKey (.object j) t.heap.nodes.length (.normal v,t.heap) := by
  obtain ⟨yes,_,ran,read⟩ := ok
  exact ⟨(Bool.and_eq_true_iff.mp yes).2,_,(IteratorIndexed.requested ran).2.2,IteratorPlan.static_get read _⟩

def Program.run (p : Program) : Option Level := do
  let (c,w) ← prepare p
  let (v,t) ← pull c w
  let u := write t "outerKey" v
  guard (boundName u "nestedKey" p.nested && boundName u "outerKey" p.outer)
  let (r,z) ← pull c u
  guard (expected z r p.following)
  return z

def Accepted (p : Program) (z : Level) : Prop :=
  ∃ c w v t r, prepare p = some (c,w) ∧ Pulled c w v t ∧
    let u := write t "outerKey" v
    boundName u "nestedKey" p.nested = true ∧ boundName u "outerKey" p.outer = true ∧
    Pulled c u r z ∧ expected z r p.following = true

theorem accepted_iff {p : Program} {z} : p.run = some z ↔ Accepted p z := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,setup,rest⟩ := unpack ok
    obtain ⟨⟨_,_⟩,first,rest⟩ := unpack rest
    obtain ⟨_,both,rest⟩ := unpack rest
    obtain ⟨⟨_,_⟩,last,rest⟩ := unpack rest
    obtain ⟨_,yes,eq⟩ := unpack rest
    cases eq
    obtain ⟨inner,outer⟩ := Bool.and_eq_true_iff.mp (guarded both)
    exact ⟨_,_,_,_,_,setup,pull_iff.mp first,inner,outer,pull_iff.mp last,guarded yes⟩
  · rintro ⟨c,w,v,t,r,setup,first,inner,outer,last,yes⟩
    have seen : (guard (boundName (write t "outerKey" v) "nestedKey" p.nested &&
        boundName (write t "outerKey" v) "outerKey" p.outer) : Option Unit) = some () := by
      rw [inner,outer];rfl
    have final : (guard (expected z r p.following) : Option Unit) = some () := by rw [yes];rfl
    exact repack setup (repack (pull_iff.mpr first) (repack seen
      (repack (pull_iff.mpr last) (repack final rfl))))
end JsProof.Test262.IteratorReentry

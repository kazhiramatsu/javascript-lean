import Test262Assert
import Test262UsingConstantRead
import Test262UsingConstantJobs
import Test262UsingThrowBody

/-!
A singleton for-of pull or a successful strict equality test reaches the assignment. Its receiver name resolves to the strict immutable lexical binding before evaluation of the object literal. The literal allocation and @@dispose method installation precede the TypeError. The object is never registered.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingConstant
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)


open UsingOrder (begin Created hint success Succeeded)
open ResourceStack (load Reads load_iff)
open UsingThrow (allocate outerId resource)

inductive Reached : Bool → Prop where
  | classic : (∀ d, nullValue = Objects.Value.primitive d → Harness.strict d .null = true) → Reached false
  | iterated : ForOf.Sparse.Literal [some nullValue] input →
      ForOf.Sparse.Pull .direct input 0 (.value nullValue,ForOf.Sparse.realm input) →
      ArrayIterator.Created ctx → Reached true

theorem reached (b : Bool) : Reached b := by
  cases b
  · exact .classic (by intro d eq; cases eq; rfl)
  · exact .iterated singleton.1 singleton.2.1 (ArrayIterator.created ctx)

def fresh (f : Frame) : Option (ObjectId × Frame) := do
  let (.object i,t) ← ResourceEffect.literal f (resource .sync .empty) | none
  guard (f.heap.node i).isNone
  let o ← t.heap.node i
  let .data (.object m) true true true ← o.own (.symbol (ResourceStack.marker .sync)) | none
  guard (ResourceStack.callable t.heap m)
  return (i,t)

def Fresh (f : Frame) (i : ObjectId) (t : Frame) : Prop :=
  ResourceEffect.literal f (resource .sync .empty) = some (.object i,t) ∧ f.heap.node i = none ∧
    ∃ o m, t.heap.node i = some o ∧ o.own (.symbol (ResourceStack.marker .sync)) =
      some (.fresh (.object m)) ∧ ResourceStack.callable t.heap m = true

theorem made {f i t} (ok : fresh f = some (i,t)) : Fresh f i t := by
  obtain ⟨⟨v,u⟩,rhs,rest⟩ := unpack ok
  cases v <;> try cases rest;done
  obtain ⟨_,free,rest⟩ := unpack rest
  obtain ⟨o,stored,rest⟩ := unpack rest
  obtain ⟨d,descriptor,rest⟩ := unpack rest
  cases d with
  | accessor => cases rest
  | data value w e c =>
    cases value <;> try cases rest;done
    cases w <;> cases e <;> cases c <;> try cases rest;done
    obtain ⟨_,call,last⟩ := unpack rest
    cases last
    exact ⟨rhs,Option.isNone_iff_eq_none.mp (guarded free),o,_,stored,descriptor,guarded call⟩

def attempt (p : Program) (f : Frame) : Option World := do
  let k := hint p.async
  guard (load k f.heap 2 "TypeError" = some (.object 20))
  let (_,t) ← fresh (allocate p.async f)
  let (e,h) := ResourcePromise.makeError 12 t.heap
  guard (load k h e "constructor" = some (.object 20))
  if p.async then reject (outerId f) e h else return h

def Observed (p : Program) (f : Frame) (u : World) : Prop :=
  let k := hint p.async
  Reads k f.heap 2 "TypeError" (.object 20) ∧ Reached p.iterated ∧
    ∃ i t, Fresh (allocate p.async f) i t ∧
      (∀ j s env strict depth, Cell j s env strict depth (.object i)) ∧
      let err := ResourcePromise.makeError 12 t.heap
      t.heap.node err.1 = none ∧ err.2.extra.errorData err.1 = true ∧
        err.2.node err.1 = some {prototype:=some 12} ∧
        Reads k err.2 err.1 "constructor" (.object 20) ∧
        (if p.async then Rejected p.iterated (outerId f) err.1 err.2 u else
          Resources.next (cursor false err.1) = .done (.error (.object err.1)) ∧
          Close p.iterated err.2 ∧ u = err.2)

theorem observed {p f u} (ok : attempt p f = some u) : Observed p f u := by
  obtain ⟨_,expected,rest⟩ := unpack ok
  obtain ⟨⟨i,t⟩,value,rest⟩ := unpack rest
  obtain ⟨_,ctor,last⟩ := unpack rest
  refine ⟨load_iff.mp (gate.mp expected),reached _,i,t,made value,
    fun _ _ _ _ _ => cell ..,t.heap.allocate_fresh {prototype:=some 12},ite_eq_left rfl,
    t.heap.node_allocate {prototype:=some 12},load_iff.mp (gate.mp ctor),?_⟩
  cases b : p.async <;> rw [b] at last
  · exact ⟨immediate _,closed _ _,(Option.some.inj last).symm⟩
  · exact rejected last _

def run (p : Program) : Option World := do
  let f ← begin p.async []
  attempt p f

def verify (helpers : Bool) (p : Program) :=
  decide (p.async = helpers) && (run p).any (success p.async)

structure Passed (helpers : Bool) (p : Program) : Prop where
  mode : p.async = helpers
  nullish : ∀ {S} (ops : Resources.Lookup S) h, registration p.async ops h =
    some (records p.async,h)
  calls : ∃ f u, Created p.async [] f ∧ Observed p f u ∧ Succeeded p.async u

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨same,check⟩ := ok
  cases r : run p with
  | none => rw [r] at check; cases check
  | some h =>
    rw [r] at check
    obtain ⟨f,start,called⟩ := unpack r
    exact ⟨same,fun {_} => registered _,f,h,UsingOrder.created start,observed called,UsingOrder.succeeded check⟩

end JsProof.Test262.UsingConstant

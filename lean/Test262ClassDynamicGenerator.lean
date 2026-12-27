import Test262ClassDynamicBody

/-!
A dynamic generator invocation returns a fresh suspended object. Only
the next method read and the current resume phase determine the next
iteration result. Fresh ordinary result objects expose value and done.
The test language requests exactly two yielded values.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDynamic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open GeneratorMeta (Probe)

inductive Phase where
  | start | second | after | done
  deriving Repr

structure Iterator where
  graph : Graph
  id : ObjectId
  phase : Phase

def initial (h : Graph) (proto : ObjectId) : Iterator :=
  let (id,t) := h.heap.allocate {prototype := some proto}
  ⟨{h with heap := t},id,.start⟩

def begin (r : Result) : Option Iterator := do
  let .object proto ← r.graphOf.data r.fn (key "prototype") | none
  return initial r.graphOf proto

def Started (r : Result) (it : Iterator) :=
  ∃ proto, r.graphOf.data r.fn (key "prototype") = some (.object proto) ∧
    Get GeneratorMeta.poisonCall r.graphOf.heap r.fn (key "prototype") (.object r.fn) 12
      (.normal (.object proto),r.graphOf.heap) ∧ it = initial r.graphOf proto

structure Emission where
  value : V
  phase : Phase
  done : Bool

def bodyStep (code : Code) (arg : Nat) : Phase → Option Emission
  | .start => do
    let .pair x _ _ := code.body | none
    return ⟨← argument code arg x,.second,false⟩
  | .second => do
    let .pair _ y n := code.body | none
    return ⟨← multiply code arg y n,.after,false⟩
  | .after | .done => some ⟨.undef,.done,true⟩

inductive Emits (code : Code) (arg : Nat) : Phase → Emission → Prop where
  | first : code.body = .pair x y n → argument code arg x = some v →
      Emits code arg .start ⟨v,.second,false⟩
  | second : code.body = .pair x y n → Multiplied code arg y n v →
      Emits code arg .second ⟨v,.after,false⟩
  | finish : Emits code arg .after ⟨.undef,.done,true⟩
  | exhausted : Emits code arg .done ⟨.undef,.done,true⟩

def output (it : Iterator) (e : Emission) : ObjectId × Iterator :=
  let (id,t) := it.graph.heap.allocate (GeneratorMeta.resultObject e.value e.done)
  (id,⟨{it.graph with heap := t},it.id,e.phase⟩)

def resume (code : Code) (arg : Nat) (it : Iterator) : Option (V × Iterator) := do
  let method ← it.graph.data it.id (key "next")
  guard (decide (method = .object GeneratorMeta.Method.next.id))
  let e ← bodyStep code arg it.phase
  let (id,t) := output it e
  return (← t.graph.data id (key "value"),t)

def Resumed (code : Code) (arg : Nat) (it : Iterator) (v : V) (t : Iterator) :=
  it.graph.data it.id (key "next") = some (.object GeneratorMeta.Method.next.id) ∧
  Get GeneratorMeta.poisonCall it.graph.heap it.id (key "next") (.object it.id) 12
    (.normal (.object GeneratorMeta.Method.next.id),it.graph.heap) ∧
  ∃ e id, Emits code arg it.phase e ∧ output it e = (id,t) ∧
    t.graph.data id (key "value") = some v ∧
    Get GeneratorMeta.poisonCall t.graph.heap id (key "value") (.object id) 12
      (.normal v,t.graph.heap)

variable {r : Result} {code : Code} {arg : Nat} {it t : Iterator} {p : Phase} {e : Emission} {v : V}

theorem begin_iff : begin r = some it ↔ Started r it := by
  constructor
  · intro ok
    obtain ⟨x,proto,done⟩ := unpack ok
    cases x <;> cases done
    exact ⟨_,proto,GeneratorMeta.data_get proto _,rfl⟩
  · rintro ⟨_,proto,_,rfl⟩
    exact repack proto rfl

theorem emits_iff : bodyStep code arg p = some e ↔ Emits code arg p e := by
  constructor
  · intro ok
    cases p with
    | start =>
      unfold bodyStep at ok
      cases kind : code.body <;> rw [kind] at ok <;> try cases ok
      obtain ⟨_,ran,done⟩ := unpack ok
      cases done
      exact .first kind ran
    | second =>
      unfold bodyStep at ok
      cases kind : code.body <;> rw [kind] at ok <;> try cases ok
      obtain ⟨_,ran,done⟩ := unpack ok
      cases done
      exact .second kind (multiply_iff.mp ran)
    | after => cases ok; exact .finish
    | done => cases ok; exact .exhausted
  · intro emitted
    cases emitted with
    | first kind ran =>
      unfold bodyStep
      rw [kind]
      exact repack ran rfl
    | second kind ran =>
      unfold bodyStep
      rw [kind]
      exact repack (multiply_iff.mpr ran) rfl
    | finish | exhausted => rfl

theorem resume_iff : resume code arg it = some (v,t) ↔ Resumed code arg it v t := by
  constructor
  · intro ok
    obtain ⟨_,found,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    rw [of_decide_eq_true (guarded same)] at found
    obtain ⟨e,step,ok⟩ := unpack ok
    obtain ⟨_,seen,done⟩ := unpack ok
    cases done
    exact ⟨found,GeneratorMeta.data_get found _,_,_,emits_iff.mp step,rfl,seen,
      GeneratorMeta.data_get seen _⟩
  · rintro ⟨found,_,_,_,step,out,seen,_⟩
    cases out
    exact repack found (repack (x := ()) (by rw [decide_eq_true rfl];rfl)
      (repack (emits_iff.mpr step) (repack seen rfl)))

theorem output_value (it : Iterator) (e : Emission) :
    let (id,t) := output it e
    Get GeneratorMeta.poisonCall t.graph.heap id (key "value") (.object id) 12
      (.normal e.value,t.graph.heap) ∧
    Get GeneratorMeta.poisonCall t.graph.heap id (key "done") (.object id) 12
      (.normal (flag e.done),t.graph.heap) :=
  ⟨⟨_,.own (it.graph.heap.node_allocate (GeneratorMeta.resultObject e.value e.done)) rfl,.data⟩,
   ⟨_,.own (it.graph.heap.node_allocate (GeneratorMeta.resultObject e.value e.done)) rfl,.data⟩⟩
end JsProof.Test262.ClassDynamic

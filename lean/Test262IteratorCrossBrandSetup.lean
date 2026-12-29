import Test262IteratorCrossBrandRealm

/-! Both halves create an actual suspended map helper. A generator
expression used to find the common prototype is invoked immediately.
A named generator argument remains deferred until after callee lookup. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorCrossBrand
open Objects Values
open Iteration.CrossBrand
open GeneratorMeta (guarded)
open IteratorRealmResult (items)
open IteratorTrace (Memory Cell data helperProto)
open IteratorInputs (context callback)
open IteratorConsumer (beginHelper Began)

def mapped (h : Memory) (input : List Nat) : Option (ObjectId × Memory) := do
  let (i,t) ← IteratorRealms.values h (items input)
  beginHelper context .map t i (.object callback)

def Mapped (h : Memory) (input : List Nat) (j : ObjectId) (u : Memory) :=
  ∃ i t, IteratorRealms.Source h (items input) i t ∧
    Began context .map t i (.object callback) j u

theorem mapping {h input j u} (ok : mapped h input = some (j,u)) : Mapped h input j u := by
  obtain ⟨⟨i,t⟩,src,ran⟩ := Assign.bind_some_iff.mp ok
  exact ⟨i,t,IteratorRealms.source src,IteratorConsumer.began ran⟩

inductive Argument where
  | existing (id : ObjectId)
  | deferred

def setup (input : List Nat) : Brand → Option (Argument × Memory)
  | .empty => do
    let (i,t) ← generate initial
    let p ← parent t i
    let q ← parent t p
    guard (decide (q = genProto))
    let (j,u) ← mapped t input
    return (.existing j,u)
  | .helper => do
    let (j,t) ← mapped initial input
    let p ← parent t j
    guard (decide (p = helperProto))
    return (.deferred,t)

def Parent (h : Memory) (i j : ObjectId) :=
  ∀ realm : Boxing.Realm Cell, Lineage.objectGet realm h (.object i) =
    some (.normal (.object j),h)

inductive Ready (input : List Nat) : Brand → Argument → Memory → Prop where
  | generator {i t p j u} : Generated initial i t → Parent t i p → Parent t p genProto →
      Mapped t input j u → Ready input .empty (.existing j) u
  | helper {j t} : Mapped initial input j t → Parent t j helperProto →
      Ready input .helper .deferred t

theorem ready {input brand arg h} (ok : setup input brand = some (arg,h)) :
    Ready input brand arg h := by
  cases brand with
  | empty =>
    rw [setup] at ok
    obtain ⟨⟨i,t⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨p,first,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨q,second,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,eq,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨j,u⟩,built,last⟩ := Assign.bind_some_iff.mp rest
    rw [of_decide_eq_true (guarded eq)] at second
    cases last
    exact .generator (generated made) (parent_read first) (parent_read second) (mapping built)
  | helper =>
    rw [setup] at ok
    obtain ⟨⟨j,t⟩,built,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨p,first,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,eq,last⟩ := Assign.bind_some_iff.mp rest
    rw [of_decide_eq_true (guarded eq)] at first
    cases last
    exact .helper (mapping built) (parent_read first)

def evaluate (h : Memory) : Argument → Option (Slots × Memory)
  | .deferred => do
    let (_,t) ← generate h
    return (ordinary,t)
  | .existing i => do
    let f ← (data h).frames.lookup i
    let .suspendedStart := f.phase | none
    return (Iteration.CrossBrand.helper f.outer,h)

inductive Evaluated (h : Memory) : Argument → Slots → Memory → Prop where
  | generator {i t} : Generated h i t → Evaluated h .deferred ordinary t
  | suspended {i f} : (data h).frames.lookup i = some f → f.phase = .suspendedStart →
      Evaluated h (.existing i) (Iteration.CrossBrand.helper f.outer) h

theorem evaluated {h x slots t} (ok : evaluate h x = some (slots,t)) :
    Evaluated h x slots t := by
  cases x with
  | deferred =>
    obtain ⟨⟨_,_⟩,made,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .generator (generated made)
  | existing i =>
    rw [evaluate] at ok
    obtain ⟨f,lookup,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next phase => cases rest; exact .suspended lookup phase
    · cases rest

end JsProof.Test262.IteratorCrossBrand

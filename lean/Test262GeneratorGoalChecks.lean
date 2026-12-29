import Test262GeneratorGoalThrow
import Test262GeneratorGoalRealm
import Test262GeneratorGoalRead

/-!
HostEnsureCanCompileStrings permits the string arguments here.
Acceptance of the one-argument call produces a closure with deferred
source. Its body is not evaluated. Separate reads of the invalid
defaults determine the site of the two exceptions, including the
throw delivered by a resumed outer generator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorGoal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii World generatorBase generatorCtor functionCtor generatorProto)

def fails (k : Family) (xs : List Text) (i : Site) : Bool :=
  match compile true k xs with
  | some (.permitted _ (some j)) => decide (i = j)
  | _ => false

theorem failed {k xs i} (ok : fails k xs i = true) : SyntaxError k xs i := by
  apply syntax_iff.mp
  cases step : compile true k xs with
  | none => rw [fails,step] at ok; cases ok
  | some e =>
    cases e with
    | denied => rw [fails,step] at ok; cases ok
    | permitted s result =>
      cases result with
      | none => rw [fails,step] at ok; cases ok
      | some j =>
        have eq : i = j := of_decide_eq_true (by rw [fails,step] at ok; exact ok)
        cases eq
        exact ⟨s,rfl⟩

def valid (xs : List Text) :=
  match compile true .generator xs with
  | some (.permitted ⟨⟨none,.empty⟩,⟨some _,.suspend⟩⟩ none) => true
  | _ => false

structure Deferred where
  source : Source
  proto : ObjectId
  id : ObjectId
  heap : Store

def install (h : World) (s : Source) : Deferred :=
  let (p,t) := h.heap.allocate GeneratorMeta.prototypeObject
  let (i,u) := t.allocate (GeneratorMeta.fn generatorBase "anonymous" 0 [GeneratorMeta.link p true])
  ⟨s,p,i,u⟩

def Created (h : World) (xs : List Text) : Prop :=
  ∃ s x, compile true .generator xs = some (.permitted s none) ∧
    s.formals = ⟨none,.empty⟩ ∧ s.body = ⟨some x,.suspend⟩ ∧
    h.data generatorCtor (key "prototype") = some (.object generatorBase) ∧
    let f := install h s
    f.source = s ∧ f.proto ≠ f.id ∧ h.heap.node f.id = none ∧
    f.heap.node f.proto = some GeneratorMeta.prototypeObject ∧
    f.heap.node f.id = some (GeneratorMeta.generatorObject f.proto "anonymous" {})

theorem created {h : World} {xs}
    (link : h.data generatorCtor (key "prototype") = some (.object generatorBase))
    (ok : valid xs = true) : Created h xs := by
  obtain ⟨s,x,accepted,p,b⟩ : ∃ s x, compile true .generator xs = some (.permitted s none) ∧
      s.formals = ⟨none,.empty⟩ ∧ s.body = ⟨some x,.suspend⟩ := by
    unfold valid at ok
    split at ok
    next z q => exact ⟨_,_,q,rfl,rfl⟩
    next => cases ok
  let a := h.heap.allocate GeneratorMeta.prototypeObject
  let f := GeneratorMeta.generatorObject a.1 "anonymous" {}
  have prior : a.2.node a.1 = some GeneratorMeta.prototypeObject := h.heap.node_allocate _
  have ne : a.1 ≠ (a.2.allocate f).1 := Nat.ne_of_lt (Heap.node_lt prior)
  have fresh : h.heap.node (a.2.allocate f).1 = none := by
    cases step : h.heap.node (a.2.allocate f).1 with
    | none => rfl
    | some old =>
      have stale := Heap.allocate_preserves step GeneratorMeta.prototypeObject
      have miss : a.2.node (a.2.allocate f).1 = none := Heap.allocate_fresh a.2 f
      rw [← show a.2 = (h.heap.allocate GeneratorMeta.prototypeObject).2 from rfl,miss] at stale
      cases stale
  exact ⟨s,x,accepted,p,b,link,rfl,ne,fresh,Heap.allocate_preserves prior f,a.2.node_allocate f⟩

end JsProof.Test262.GeneratorGoal

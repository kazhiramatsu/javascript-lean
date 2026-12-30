import Test262SmAsyncEscapeRead

/-!
Actual Script data properties and ordinary [[Set]]. Keep the new function's own prototype distinct from the concise method and async arrow. The new objects are unreachable during allocation and linked before subsequent evaluations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAsyncEscape
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

open GeneratorMeta (fn link hidden)

structure Cells where
  current : V := .undef
  obj : V := .undef
  result : V := .undef
  arrow : V := .undef

def Cells.root (v : Cells) : Object :=
  let base := (HarnessSelf.initial.node 1).getD {}
  {base with properties := [TryCatch.global "test" (.object 35),
    TryCatch.global "async" v.current,TryCatch.global "obj" v.obj,
    TryCatch.global "z" v.result,TryCatch.global "w" v.arrow,
    hidden "eval" (.object 36) true] ++ base.properties}

inductive Slot where | current | obj | result | arrow

def Slot.name : Slot → String
  | .current => "async" | .obj => "obj" | .result => "z" | .arrow => "w"

def Cells.get (v : Cells) : Slot → V
  | .current => v.current | .obj => v.obj | .result => v.result | .arrow => v.arrow

def Cells.assign (v : Cells) (x : Slot) (w : V) :=
  match x with
  | .current => {v with current := w}
  | .obj => {v with obj := w}
  | .result => {v with result := w}
  | .arrow => {v with arrow := w}

def initial : World :=
  let t := HarnessSelf.initial.setNode 1 (Cells.root {})
  let m := t.allocate (fn 27 "test" 1 [link 37 true])
  let u := m.2.allocate (fn 27 "eval" 1)
  (u.2.allocate {prototype := some 0,properties := [hidden "constructor" (.object 35) true]}).2

def Has (h : World) (v : Cells) := h.node 1 = some v.root

theorem initialized : Has initial {} ∧ SmCaught.Ready initial ∧
    Get TryCatch.calls initial 1 (key "eval") (.object 1) 1 (.normal (.object 36),initial) ∧
    Get TryCatch.calls initial 1 (key "test") (.object 1) 1 (.normal (.object 35),initial) :=
  ⟨rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

theorem Cells.own (v : Cells) (x : Slot) :
    v.root.own (key x.name) = some (.data (v.get x) true true false) := by cases x <;> rfl

theorem Has.read (ok : Has h v) (x : Slot) :
    Get TryCatch.calls h 1 (key x.name) (.object 1) 1 (.normal (v.get x),h) :=
  ⟨_,.own ok (v.own x),.data⟩

def update (h : World) (v : Cells) (x : Slot) (w : V) :=
  h.setNode 1 (v.assign x w).root

theorem Has.write (ok : Has h v) (x : Slot) (w : V) :
    Set TryCatch.calls h 1 (key x.name) w (.object 1) 1 (.normal true,update h v x w) ∧
    Has (update h v x w) (v.assign x w) := by
  have installed : (v.assign x w).root = v.root.put (key x.name) (.data w true true false) := by
    cases x <;> rfl
  refine ⟨?_,Heap.node_setNode ok _⟩
  rw [update,installed]
  exact ⟨_,.own ok (v.own x),.data (.replace ok (v.own x))⟩

def methodFn := fn 27 "async" 0
def arrowFn := fn 28 "w" 1
def receiver (i : Nat) : Object :=
  {prototype := some 0,properties := [(key "async",.fresh (.object (i+1)))]}

def pair (h : World) (f : Object) (g : Object) := ((h.allocate f).2.allocate g).2

def withMethod (h : World) := pair h (receiver h.nodes.length) methodFn

def ordinary (i : ObjectId) := fn 27 "async" 0 [link (i+1) true]

def withFunction (h : World) :=
  pair h (ordinary h.nodes.length)
    {prototype := some 0,properties := [hidden "constructor" (.object h.nodes.length) true]}

theorem Has.pair (ok : Has h v) (f g) : Has (pair h f g) v :=
  Heap.allocate_preserves (Heap.allocate_preserves ok f) g

theorem cells_distinct {h : World} (ok : Has h v) (f : Object) :
    h.nodes.length ≠ 1 ∧ h.nodes.length + 1 ≠ 1 := by
  have none : (h.allocate f).1 ≠ 1 := by
    intro eq
    have impossible := h.allocate_fresh f
    rw [eq,show h.node 1 = _ from ok] at impossible;cases impossible
  have h' : h.nodes.length ≠ 0 := by
    cases h with
    | mk nodes extra =>
      cases nodes with
      | nil => cases ok
      | cons => exact Nat.succ_ne_zero _
  exact ⟨none,fun eq => h' (Nat.succ.inj eq)⟩

theorem method_lookup (ok : Has h v) (x : Slot) (w) :
    let t := update (withMethod h) v x w
    Get TryCatch.calls t h.nodes.length (key "async") (.object h.nodes.length) 1
      (.normal (.object (h.nodes.length+1)),t) ∧
    t.node (h.nodes.length+1) = some methodFn := by
  obtain ⟨n,m⟩ := cells_distinct ok methodFn
  have base := Heap.allocate_preserves (h.node_allocate (receiver h.nodes.length)) methodFn
  have target := (h.allocate (receiver h.nodes.length)).2.node_allocate methodFn
  simp only [Heap.allocate,List.length_append,List.length_cons,List.length_nil] at target
  dsimp only
  refine ⟨⟨_,.own (o:=receiver h.nodes.length) ?_ rfl,.data⟩,?_⟩
  · rw [update,Heap.node_setNode_other _ n];exact base
  · rw [update,Heap.node_setNode_other _ m];exact target

theorem ordinary_lookup (ok : Has h v) (x : Slot) (w) :
    (update (withFunction h) v x w).node h.nodes.length =
      some (ordinary h.nodes.length) := by
  rw [update,Heap.node_setNode_other _ (cells_distinct ok methodFn).1]
  exact Heap.allocate_preserves (h.node_allocate _) _

theorem arrow_lookup (ok : Has h v) (x : Slot) (w) :
    (update (h.allocate arrowFn).2 v x w).node h.nodes.length = some arrowFn := by
  rw [update,Heap.node_setNode_other _ (cells_distinct ok arrowFn).1]
  exact h.node_allocate _

end JsProof.Test262.SmAsyncEscape

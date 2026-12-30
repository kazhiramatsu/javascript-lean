import Test262HarnessSelfAtom
import Test262FunctionNewRealm
import Test262GeneratorMetaRealm

/-!
Ordinary object literals, property access and non-async concise method named async. Data and shorthand definitions are pure before allocation. A missing property requires a complete prototype search. Accessors and unsupported syntax are excluded from this fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAsyncProperty
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open GeneratorMeta (World fn unpack repack)
open FunctionNew (deny)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

inductive Name where
  | main | alias | other
  deriving Repr, DecidableEq, Lean.ToExpr

def Name.id : Name → String
  | .main => "async" | .alias => "a" | .other => "other"

def initial : World := {helpers := .plain,heap := FunctionNew.start}

def read (h : World) (i : ObjectId) (k : Key) : Option V := do
  match ← search h.heap i k 3 with
  | none => some .undef
  | some ⟨_,.data v ..⟩ => some v
  | _ => none

inductive Reads (h : World) (i : ObjectId) (k : Key) : V → Prop
  | absent (miss : Search h.heap i k 3 none) : Reads h i k .undef
  | data (hit : Search h.heap i k 3 (some ⟨owner,.data v w e c⟩)) : Reads h i k v

theorem read_iff : read h i k = some v ↔ Reads h i k v := by
  constructor
  · intro ok
    obtain ⟨result,found,ok⟩ := unpack ok
    cases result with
    | none => cases ok;exact .absent (search_iff.mpr found)
    | some row =>
      obtain ⟨id,d⟩ := row
      cases d with
      | data => cases ok;exact .data (search_iff.mpr found)
      | accessor => cases ok
  · intro ok
    cases ok with
    | absent hit => exact repack (search_iff.mp hit) rfl
    | data hit => exact repack (search_iff.mp hit) rfl

theorem Reads.gets (ok : Reads h i k v) :
    Get deny h.heap i k (.object i) 3 (.normal v,h.heap) := by
  cases ok with
  | absent hit => exact ⟨_,hit,.absent⟩
  | data hit => exact ⟨_,hit,.data⟩

def base : Object := {prototype := some 0}
def method := fn 1 "async" 0
def box (f : ObjectId) : Object :=
  {base with properties := [(key "async",.fresh (.object f))]}

/-- The object literal exists when the concise ordinary method is defined. -/
def withMethod (h : World) : ObjectId × World :=
  let (i,m) := h.fresh .plain base
  let (f,n) := m.fresh .method method
  (i,{n with heap := n.heap.setNode i (box f)})

def bound (h : World) := h.heap.nodes.length

theorem method_allocated (h : World) :
    let (i,t) := withMethod h
    i = bound h ∧ h.heap.node i = none ∧
    t.heap.node i = some (box (i+1)) ∧ t.heap.node (i+1) = some method := by
  let m := (h.heap.allocate base).2
  have size : m.nodes.length = bound h + 1 := by
    simp only [m,Heap.allocate,bound,List.length_append,List.length_cons,List.length_nil]
  have owner : m.node (bound h) = some base := h.heap.node_allocate base
  change bound h = _ ∧ h.heap.node (bound h) = none ∧
    ((m.allocate method).2.setNode (bound h) (box m.nodes.length)).node (bound h) = _ ∧
    ((m.allocate method).2.setNode (bound h) (box m.nodes.length)).node (bound h+1) = _
  refine ⟨rfl,h.heap.allocate_fresh base,?_,?_⟩
  · rw [Heap.node_setNode (Heap.allocate_preserves owner method),size];rfl
  · rw [Heap.node_setNode_other _ (Nat.succ_ne_self _)]
    change (m.allocate method).2.node (bound h+1) = _
    rw [←size]
    exact m.node_allocate method

theorem method_metadata (h : World) :
    let (i,t) := withMethod h
    Reads t i (key "async") (.object (i+1)) ∧
    Reads t (i+1) (key "name") (str "async") ∧
    t.heap.node (i+1) = some method ∧ method.prototype = some 1 ∧
    method.own (key "prototype") = none := by
  obtain ⟨_,_,obj,fn⟩ := method_allocated h
  exact ⟨.data (.own obj rfl),.data (.own fn rfl),fn,rfl,rfl⟩

theorem method_function :
    (withMethod initial).2.instanceTest (.object 5) 3 = some true ∧
    (withMethod initial).2.heap.node 3 = some (fn 1 "Function" 1 [GeneratorMeta.link 1 false]) ∧
    GeneratorMeta.ancestor (withMethod initial).2.heap 1 5 1 = some true := ⟨rfl,rfl,rfl⟩

structure Field where
  name : Name
  literal : Option Nat
  deriving Repr, Lean.ToExpr

def Field.load (h : World) (f : Field) : Option V :=
  match f.literal with
  | some n => some (num n)
  | none => h.read f.name.id

def materialize (h : World) : List Field → Option (List (Key × Descriptor))
  | [] => some []
  | f::fs => do
    let v ← f.load h
    pure ((key f.name.id,.fresh v)::(←materialize h fs))

inductive Made (h : World) : List Field → List (Key × Descriptor) → Prop
  | nil : Made h [] []
  | cons {f : Field} (value : f.load h = some v) (rest : Made h fs props) :
      Made h (f::fs) ((key f.name.id,.fresh v)::props)

theorem made_iff : materialize h fs = some props ↔ Made h fs props := by
  constructor
  · induction fs generalizing props with
    | nil => intro eq;cases eq;exact .nil
    | cons f fs ih =>
      intro ok
      rw [materialize] at ok
      obtain ⟨v,found,ok⟩ := unpack ok
      obtain ⟨tail,rest,ok⟩ := unpack ok
      cases ok
      exact .cons found (ih rest)
  · intro built
    induction built with
    | nil => rfl
    | cons head _ ih => rw [materialize];exact repack head (repack ih rfl)

inductive Literal where
  | data (fs : List Field)
  | method
  deriving Repr, Lean.ToExpr

def Literal.make (h : World) : Literal → Option (ObjectId × World)
  | .method => some (withMethod h)
  | .data fs => do
    let props ← materialize h fs
    pure (h.fresh .plain {base with properties := props})

theorem missing_default :
    Reads (initial.fresh .plain base).2 4 (key "async") .undef :=
  .absent (.parent rfl rfl rfl (.missing rfl rfl rfl))

end JsProof.Test262.SmAsyncProperty

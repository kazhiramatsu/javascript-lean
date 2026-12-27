import Test262ClassBoxedTrim

/-!
The receiver comes from the current environment. Calls inspect the
retrieved method and the receiver's hidden data. The length helper uses
ordinary descriptor semantics on the non-index key and carries the
resulting graph through all subsequent commands.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBoxed
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State Brand put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open GeneratorMeta (Probe)

def valueOf (h : World) (id : ObjectId) : Option V := do
  let fn ← ObjectBox.read h id (key "valueOf")
  let v ← ObjectBox.wrapped h id
  let b ← ObjectBox.wrapperType v
  guard (decide (fn = .object b.method))
  return v

def Unboxed (h : World) (id : ObjectId) (v : V) :=
  ∃ b : Brand, Data h id (key "valueOf") (.object b.method) ∧
    ObjectBox.wrapped h id = some v ∧ ObjectBox.wrapperType v = some b ∧
    Compound.valueOf h (.object b.method) (.object id) [] = some (.normal v,h)

def observe (h : World) (id : ObjectId) : Expression → Option V
  | .localVar => some (.object id)
  | .prototype => do
    let o ← h.node id
    let parent ← o.prototype
    return .object parent
  | .valueOf => valueOf h id
  | .trim => trim h id

def Seen (h : World) (id : ObjectId) (v : V) : Expression → Prop
  | .localVar => v = .object id
  | .prototype => ∃ o parent, h.node id = some o ∧ o.prototype = some parent ∧ v = .object parent
  | .valueOf => Unboxed h id v
  | .trim => Trimmed h id v

def graph (h : World) : GeneratorMeta.World := {helpers := .property,heap := ⟨h.nodes,()⟩}

def length (h : World) (id : ObjectId) (q : Probe) : Option World := do
  let .primitive (.text _) ← ObjectBox.wrapped h id | none
  let (_,t) ← q.run (graph h) id (key "length")
  return {h with nodes := t.heap.nodes}

def Measured (h : World) (id : ObjectId) (q : Probe) (t : World) :=
  ∃ s d z, ObjectBox.wrapped h id = some (.primitive (.text s)) ∧
    q.run (graph h) id (key "length") = some (d,z) ∧
    GeneratorMeta.Probed (graph h) id (key "length") q d z ∧ t = {h with nodes := z.heap.nodes}

def bound (h : World) (x : String) : Option ObjectId := do
  let .object id ← ObjectBox.lookup h x | none
  return id

variable {h t : World} {id : ObjectId} {v : V} {e : Expression} {q : Probe} {x : String}

theorem valueOf_iff : valueOf h id = some v ↔ Unboxed h id v := by
  constructor
  · intro ok
    obtain ⟨_,method,ok⟩ := unpack ok
    obtain ⟨_,wrapped,ok⟩ := unpack ok
    obtain ⟨_,brand,ok⟩ := unpack ok
    obtain ⟨_,same,done⟩ := unpack ok
    cases done
    rw [of_decide_eq_true (guarded same)] at method
    refine ⟨_,data_iff.mp method,wrapped,brand,?_⟩
    exact repack (x := ()) rfl (repack wrapped
      (repack brand (repack (x := ()) (by rw [decide_eq_true rfl];rfl) rfl)))
  · rintro ⟨_,method,wrapped,brand,_⟩
    exact repack method.1 (repack wrapped (repack brand
      (repack (x := ()) (by rw [decide_eq_true rfl];rfl) rfl)))

theorem observe_iff : observe h id e = some v ↔ Seen h id v e := by
  cases e with
  | localVar => exact ⟨fun ok => (Option.some.inj ok).symm,fun ok => congrArg some (Eq.symm ok)⟩
  | trim => exact trim_iff
  | valueOf => exact valueOf_iff
  | prototype =>
    constructor
    · intro ok
      obtain ⟨_,node,ok⟩ := unpack ok
      obtain ⟨_,parent,done⟩ := unpack ok
      cases done
      exact ⟨_,_,node,parent,rfl⟩
    · rintro ⟨_,_,node,parent,rfl⟩
      exact repack node (repack parent rfl)

theorem length_iff : length h id q = some t ↔ Measured h id q t := by
  constructor
  · intro ok
    obtain ⟨value,wrapped,ok⟩ := unpack ok
    cases value with
    | primitive d =>
      cases d <;> try cases ok
      obtain ⟨⟨_,_⟩,ran,done⟩ := unpack ok
      cases done
      exact ⟨_,_,_,wrapped,ran,GeneratorMeta.probed ran,rfl⟩
    | _ => cases ok
  · rintro ⟨_,_,_,wrapped,ran,_,rfl⟩
    exact repack wrapped (repack ran rfl)

theorem bound_iff : bound h x = some id ↔ ObjectBox.lookup h x = some (.object id) := by
  constructor
  · intro ok
    obtain ⟨value,seen,ok⟩ := unpack ok
    cases value <;> cases ok
    exact seen
  · intro seen
    exact repack seen rfl
end JsProof.Test262.ClassBoxed

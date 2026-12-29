import Test262PrototypeGlobals
import ObjectDelete

/-! Three independent consequences of a frozen data descriptor.
For-in membership accounts for an inherited enumerable property of the
same name. Helper writes compare the readback. A failed delete converts
to a TypeError only when the operator is used in strict code. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeGuards
open Objects
open PrototypeGlobals (initial State World key invoke)
open DescriptorScripts (V)

variable {S : Type} {h : Heap S} {i : ObjectId} {k : Key} {o : Object} {v : V}

def Fixed (h : Heap S) (i : ObjectId) (k : Key) (v : V) :=
  ∃ o, h.node i = some o ∧ o.own k = some (.data v false false false)

theorem hidden (slot : Fixed h i k v) : ¬ Properties.Enumerates h i k := by
  obtain ⟨o,node,own⟩ := slot
  intro seen
  cases seen with
  | own hit got visible =>
    cases Option.some.inj (node.symm.trans hit)
    rw [own] at got
    cases got
    cases visible
  | parent hit absent =>
    cases Option.some.inj (node.symm.trans hit)
    rw [own] at absent
    cases absent

theorem read_only (slot : Fixed h i k v) (call : Calls S) (trial : V) (diff : v ≠ trial) :
    Properties.WriteProbe call h i k v trial false h := by
  obtain ⟨o,node,own⟩ := slot
  exact ⟨h,v,⟨_,.own node own,.readonly⟩,⟨_,.own node own,.data⟩,
    Bool.eq_false_iff.mpr (fun yes => diff ((Properties.same_iff _ _).mp yes)),
    .inr ⟨rfl,rfl⟩⟩

def Refuses (h : Heap S) (i : ObjectId) (k : Key) :=
  Properties.delete h i k = some (.normal false,h) ∧
  (Deletion.remove h i k).map (Deletion.enforce false) = some (.normal false,h) ∧
  (Deletion.remove h i k).map (Deletion.enforce true) = some (.typeError,h)

theorem refuses (slot : Fixed h i k v) : Refuses h i k := by
  obtain ⟨o,node,own⟩ := slot
  refine ⟨?_,Deletion.locked_status node own rfl⟩
  simp only [Properties.delete,node,own] <;> rfl

inductive Owner where
  | object | function
  deriving Repr, Lean.ToExpr

def Owner.id : Owner → ObjectId
  | .object => PrototypeGlobals.object
  | .function => PrototypeGlobals.function

def Owner.prototype : Owner → ObjectId
  | .object => PrototypeGlobals.root
  | .function => PrototypeGlobals.parent

def prototypeKey := key "prototype"

theorem fixed (c : Owner) : Fixed initial c.id prototypeKey (.object c.prototype) := by
  cases c
  · exact ⟨PrototypeGlobals.ctor "Object" PrototypeGlobals.root,rfl,rfl⟩
  · exact ⟨PrototypeGlobals.ctor "Function" PrototypeGlobals.parent,rfl,rfl⟩

def trialId := initial.nodes.length
def withTrial := (initial.allocate (PrototypeGlobals.metadata 0 "" PrototypeGlobals.parent)).2

theorem trial_fixed (c : Owner) : Fixed withTrial c.id prototypeKey (.object c.prototype) := by
  cases c
  · exact ⟨PrototypeGlobals.ctor "Object" PrototypeGlobals.root,rfl,rfl⟩
  · exact ⟨PrototypeGlobals.ctor "Function" PrototypeGlobals.parent,rfl,rfl⟩

theorem different (c : Owner) : Objects.Value.object c.prototype ≠ .object trialId := by
  cases c <;> decide

theorem write_unchanged (c : Owner) :
    Properties.WriteProbe invoke withTrial c.id prototypeKey (.object c.prototype)
      (.object trialId) false withTrial ∧
    Objects.Get invoke withTrial c.id prototypeKey (.object c.id) 1
      (.normal (.object c.prototype),withTrial) := by
  refine ⟨read_only (trial_fixed c) invoke _ (different c),?_⟩
  obtain ⟨o,node,own⟩ := trial_fixed c
  exact ⟨_,.own node own,.data⟩

end JsProof.Test262.PrototypeGuards

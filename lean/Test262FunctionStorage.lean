import ObjectFunctionSurface
import Test262FunctionMetadataHeap
import Test262DescriptorOperations

/-! Fresh application of SetFunctionLength and SetFunctionName over
ordinary declarations and expressions with plain parameters, followed
by fresh FromPropertyDescriptor snapshots of individual metadata fields.
Only the observed keys and prototype chain are represented. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionStorage
open Objects
open FunctionSurface (Store V key num info ascii)

def parent : ObjectId := 1
def lengthKey := key "length"
def infoName := key "name"

def code (name : Option String) (ps : List String) : FunctionMetadata.FunctionValue :=
  ⟨.regular,name,ps.map (fun p => ⟨p,none⟩),true⟩

def closure (name : Option String) (inferred : String) (ps : List String) : Object :=
  { (code name ps).slots (ascii inferred) .data with prototype:=some parent }

def fresh (h : Store) (name : Option String) (inferred : String) (ps : List String) :=
  h.allocate (closure name inferred ps)

theorem arity (name : Option String) (ps : List String) :
    (code name ps).arity = ps.length := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem length (name : Option String) (inferred : String) (ps : List String) :
    (closure name inferred ps).own lengthKey = some (info (num ps.length)) := by
  change some (info (num (code name ps).arity)) = _
  rw [arity]

theorem named (s inferred : String) (ps : List String) :
    (closure (some s) inferred ps).own infoName = some (info (FunctionSurface.str s)) := rfl

variable {h t : Store} {i j : ObjectId} {k : Key} {name : Option String}
  {inferred : String} {ps : List String}

theorem allocated (ok : fresh h name inferred ps = (j,t)) :
    h.node j = none ∧ t.node j = some (closure name inferred ps) ∧
    ∀ i o, h.node i = some o → t.node i = some o := by
  unfold fresh at ok
  generalize eq : closure name inferred ps = obj at *
  cases ok
  exact ⟨h.allocate_fresh obj,h.node_allocate obj,fun _ _ hit => Heap.allocate_preserves hit _⟩

theorem disjoint {m : Store} {p q : List String}
    (left : fresh h (some "fun") "" p = (i,m))
    (right : fresh m (some "fun") "" q = (j,t)) :
    i ≠ j ∧ t.node i = some (closure (some "fun") "" p) := by
  obtain ⟨_,hit,_⟩ := allocated left
  obtain ⟨absent,_,kept⟩ := allocated right
  exact ⟨(fun eq => by cases eq; rw [absent] at hit; cases hit), kept _ _ hit⟩

def capture (h : Store) (i : ObjectId) (k : Key) : Option (ObjectId × Store) := do
  let o ← h.node i
  let d ← o.own k
  return h.allocate (DescriptorScripts.attributes d)

def Captured (h : Store) (i : ObjectId) (k : Key) (j : ObjectId) (t : Store) :=
  ∃ o d, h.node i = some o ∧ o.own k = some d ∧ h.node j = none ∧
    t.node j = some (DescriptorScripts.attributes d) ∧ t.node i = some o

theorem captured (ok : capture h i k = some (j,t)) : Captured h i k j t := by
  obtain ⟨o,node,r⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨d,hit,r⟩ := Assign.bind_some_iff.mp r
  cases r
  exact ⟨o,d,node,hit,h.allocate_fresh (DescriptorScripts.attributes d),
    h.node_allocate (DescriptorScripts.attributes d),Heap.allocate_preserves node (DescriptorScripts.attributes d)⟩

theorem fields (v : V) (w e c : Bool) :
    let a := DescriptorScripts.attributes (.data v w e c)
    a.own (key "value") = some (.fresh v) ∧
    a.own (key "writable") = some (.fresh (FunctionSurface.flag w)) ∧
    a.own (key "enumerable") = some (.fresh (FunctionSurface.flag e)) ∧
    a.own (key "configurable") = some (.fresh (FunctionSurface.flag c)) :=
  ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.FunctionStorage

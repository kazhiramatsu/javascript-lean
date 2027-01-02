import JModelPrimitiveParentRead

/-! The path starts with the global's own binding. A prototype
member is required on the instance side. The expected parent uses
the same realm, with both links observed for prototype references. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.PrimitiveParent
open Objects (Heap ObjectId Object Key Calls)
open Test262 Test262.PrimitiveSurface
open Test262.PrimitiveHome (key)
open Test262.IntrinsicPlans (Trace Code trace_iff bind_iff equal equal_iff ensure ensure_iff)
variable {p : PrimitiveSurface.Path} {h t : Heap Unit} {s : Site} {i : ObjectId} {k : Key}
  {v : Objects.Value}

def pair (name : String) (i j : ObjectId) : Code Unit Unit :=
  (equal 0 (key name) (.object i)).bind fun _ => equal i (key "prototype") (.object j)

theorem pair_iff {name : String} {j : ObjectId} : Trace (pair name i j) h () h ↔
    Reads h 0 (key name) (.object i) ∧ Reads h i (key "prototype") (.object j) := by
  rw [pair,bind_iff]
  constructor
  · rintro ⟨_,u,first,second⟩
    obtain ⟨entry,rfl⟩ := equal_iff.mp (trace_iff.mp first)
    exact ⟨entry,value.mp second⟩
  · rintro ⟨entry,member⟩
    exact ⟨(),_,value.mpr entry,value.mpr member⟩

def address (p : PrimitiveSurface.Path) : Code Unit Unit :=
  if p.instanceSide then pair p.owner.name p.owner.id p.id
  else equal 0 (key p.owner.name) (.object p.owner.id)

structure Located (p : PrimitiveSurface.Path) : Prop where
  registered : PrimitiveSurface.entry p.owner.name = some p.owner
  path : Trace (address p) p.heap () p.heap
  holder : p.heap.node p.id = some p.node

theorem located : Bound p ↔ Located p := by
  constructor
  · intro found
    refine ⟨found.registered,?_,found.node⟩
    cases side : p.instanceSide with
    | false => rw [address,side];exact value.mpr found.root
    | true => rw [address,side];exact pair_iff.mpr ⟨found.root,found.member side⟩
  · rintro ⟨hit,path,node⟩
    cases side : p.instanceSide with
    | false =>
      rw [address,side] at path
      exact ⟨hit,value.mp path,fun yes => False.elim (Bool.noConfusion (side.symm.trans yes)),node⟩
    | true =>
      rw [address,side] at path
      exact ⟨hit,(pair_iff.mp path).1,fun _ => (pair_iff.mp path).2,node⟩

def resolve : Parent → Code Unit Unit
  | .null => .done ()
  | .function => pair "Function" 10 4
  | .object => pair "Object" 1 3
  | .error => equal 0 (key "Error") (.object 11)
  | .errorPrototype => pair "Error" 11 12

theorem resolves {parent : Parent} : parent.Resolved h ↔ Trace (resolve parent) h () h := by
  cases parent with
  | null => exact ⟨fun _ => trace_iff.mpr .done,fun _ => True.intro⟩
  | function | object | errorPrototype => exact pair_iff.symm
  | error => exact value.symm

end JsProof.JSCert.Registered.PrimitiveParent

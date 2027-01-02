import FlowIntrinsicSnapshot
import Test262PrimitiveProto

/-! A non-undefined one-hop observation that succeeds under every
callback must come from an existing data slot. This also transports
the same read through an unrelated fresh allocation. -/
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

theorem slot (present : v ≠ .undef) (read : Reads h i k v) :
    ∃ o w e c, h.node i = some o ∧ o.own k = some (.data v w e c) := by
  obtain ⟨hit,path,answer⟩ := read IntrinsicPlans.refuse
  cases path with
  | parent _ _ _ next => cases next
  | missing => cases answer; exact False.elim (present rfl)
  | @own _ o _ d n node own =>
    change Objects.Read _ h _ (some d) _ at answer
    cases answer with
    | missing => exact False.elim (present rfl)
    | data => exact ⟨_,_,_,_,node,own⟩

theorem shared (present : v ≠ .undef) (read : Reads h i k v) (other : Object) :
    Reads (h.allocate other).2 i k v := by
  obtain ⟨_,_,_,_,node,own⟩ := slot present read
  exact reads (Objects.Heap.allocate_preserves node _) own

theorem exists_value (s : Site) : s.value ≠ .undef := by
  obtain ⟨_,field⟩ := s
  cases field <;> intro bad <;> cases bad

theorem value : Trace (equal i k v) h () h ↔ Reads h i k v := by
  rw [trace_iff,equal_iff]
  exact ⟨fun seen => seen.1,fun seen => ⟨seen,rfl⟩⟩

def expected (s : Site) : PrimitiveDescriptor.Expected → Code Unit Unit
  | .reference x => equal 0 (key x.name) s.value
  | .literal text => ensure (Properties.same s.value (.primitive (.text text)))

def Matches (s : Site) (h : Heap Unit) : PrimitiveDescriptor.Expected → Prop
  | .reference x => Reads h 0 (key x.name) s.value
  | .literal text => s.value = .primitive (.text text)

theorem matching {claim : PrimitiveDescriptor.Expected} :
    Trace (expected s claim) h () t ↔ Matches s h claim ∧ h = t := by
  cases claim with
  | reference => exact trace_iff.trans equal_iff
  | literal => rw [expected,trace_iff,ensure_iff,Properties.same_iff];rfl

theorem asserted {claim : PrimitiveDescriptor.Expected} :
    PrimitiveDescriptor.Expected.Holds s claim ↔ Trace (expected s claim) s.path.heap () s.path.heap := by
  rw [matching,and_iff_left rfl]
  cases claim <;> rfl

end JsProof.JSCert.Registered.PrimitiveParent

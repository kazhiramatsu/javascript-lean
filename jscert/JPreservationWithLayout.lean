import JPreservationWithSelect
import JPreservationGlobalLayout
import JPreservationCanonical
import JPreservationCatchRead

/-!
A literal {} allocates an ordinary object inheriting from the live
Object prototype. The actual allocation primitive provides the fresh
address, post-state, and both old heap regions. No constructor result is
assumed. The allocator is shared with the subsequent environment push.
-/
namespace JsProof.JSCert.Typed.Invariant.WithStmt
open Concrete Total Total.Heap Window Control
open Script.Global (Ptr Expression quiet quiet_normal)
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st next : St} {cx : Ctx} {o : Out} {e : Expression}
variable {s t c x y z : T} {n : Nat}

def literal : Branch.Expr := F.expr_object_1 F.nil_0

def shape := newObject (loc 61) (units [79,98,106,101,99,116])
def allocated (s : T) (n : Nat) := insertObject s n shape
def pointer (n : Nat) : Ptr := ⟨address n,.objectId _⟩
def boxed (n : Nat) := F.value_object_1 (pointer n)
def ordinary := F.object_new_2 F.prealloc_object_proto_0 F.lit12

theorem pointer_clean (i : Nat) : (address i).ok = true := by
  simp [address,loc,T.ok]

theorem boxed_value (i : Nat) : (boxed i).val = address i :=
  compute_eq (k := "value_object") (xs := [address i]) r1015 (single_ok (pointer_clean i)) rfl

theorem shape_eq : ordinary.val = shape := by
  have root : (F.value_object_1 F.prealloc_object_proto_0).val = loc 61 := by
    change op {} "value_object" [F.prealloc_object_proto_0.val] = _
    have eq : F.prealloc_object_proto_0.val = loc 61 := by
      change op {} "prealloc_object_proto" [] = _
      unfold op
      rfl
    rw [eq]
    exact compute_eq r1015 (single_ok (by simp [loc,T.ok])) rfl
  have name : F.lit12.val = units [79,98,106,101,99,116] := by
    change op {} "\"Object\"" [] = _
    unfold op
    rfl
  change op {} "object_new" [(F.value_object_1 F.prealloc_object_proto_0).val,F.lit12.val] = _
  rw [root,name]
  exact compute_eq r350 (by simp [loc,units,T.ok]) rfl

theorem shape_fresh (hs : StateOK s) (a : Allocation s n) : Fresh s shape :=
  Fresh.ordinary hs (.inr ⟨61,rfl,(hs.objects _ (a.preallocated _ (by decide +kernel))).live⟩) _

structure Prepared (s : T) (n : Nat) : Prop where
  state : StateOK s
  alloc : Allocation s n

theorem Prepared.final (h : Prepared s n) : StateOK (allocated s n) :=
  h.state.insert_object h.alloc (shape_fresh h.state h.alloc)

theorem Prepared.later (h : Prepared s n) : Later s (allocated s n) :=
  (object_frame h.alloc shape).later h.state

theorem Prepared.read (h : Prepared s n) : getObj (allocated s n) (address n) = shape :=
  (h.alloc.object_alloc shape).2.2.1

theorem Prepared.live (h : Prepared s n) : IsObj (getObj (allocated s n) (address n)) :=
  h.read.symm ▸ (shape_fresh h.state h.alloc).live

theorem Prepared.value (h : Prepared s n) : Value (allocated s n) (address n) :=
  .object h.live

theorem Prepared.alloc_pair (h : Prepared s n) :
    op {} "object_alloc" [s,ordinary.val] = pair (address n) (allocated s n) := by
  rw [shape_eq]
  exact compute_eq r323 (both_ok h.state.clean (shape_fresh h.state h.alloc).live.clean)
    (by obtain ⟨m,e,rfl⟩ := h.alloc.layout; rfl)

theorem Prepared.typed (h : Prepared s n) (typed : Has .t_state s) :
    Has .t_state (allocated s n) :=
  .second (has_op (.group4 .object_alloc_2) (.cons typed (.cons ordinary.property .nil))
    h.alloc_pair)

def Prepared.store (h : Prepared st.val n) : St := ⟨_,h.typed st.property⟩

theorem Prepared.allocate (h : Prepared st.val n) :
    F.sym42 (pointer n) h.store = F.object_alloc_2 st ordinary := by
  apply Subtype.ext
  change op {} "," [address n,allocated st.val n] = _
  exact (node_eq r42 (both_ok (pointer_clean _) h.final.clean)).trans h.alloc_pair.symm

end JsProof.JSCert.Typed.Invariant.WithStmt

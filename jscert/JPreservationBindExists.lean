import JPreservationBindTyped
import JPreservationComplete

/-!
Construction uses the actual environment rules in both relations.
The values passed to the write operations are the two successive values
of the same fresh cell.
-/
namespace JsProof.JSCert.Typed.Invariant.Catch
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false


variable {s k v : T} {n : Nat} {cx : Ctx}

def address (i : Nat) : E .t_env_loc := ⟨index i,.envId i⟩
def keyOf (h : Ready s cx.val k v n) : E .t_string := ⟨k,h.key.typed⟩
def valueOf (h : Ready s cx.val k v n) : E .t_value := ⟨v,h.value.typed⟩
def openStore (typed : Has .t_state (opened s n)) : St := ⟨opened s n,typed⟩
def initStore (h : Ready s cx.val k v n) (typed : Has .t_state (opened s n)) : St :=
  ⟨written s n k Concrete.undef,h.has_init typed⟩
def finalStore (h : Ready s cx.val k v n) (typed : Has .t_state (opened s n)) : St :=
  ⟨written s n k v,h.has_written typed⟩

theorem create_pair (h : Ready s cx.val k v n) (typed : Has .t_state (opened s n)) :
    Paired (.expr (openStore typed) cx
      (F.spec_env_record_create_mutable_binding_3 (address n) (keyOf h) F.None_0)
      (F.out_void_1 (initStore h typed))) := by
  let empty : E .t_decl_env_record := ⟨nilV,.emptyEnv⟩
  let mode := F.mutability_of_bool_1 F.false_0
  have b : F.false_0 = F.unsome_default_2 F.false_0 F.None_0 := by
    apply Subtype.ext
    change F.false_0.val = op {} "unsome_default" [F.false_0.val,(F.None_0 (a := .t_bool)).val]
    rw [flag_false,none_eq,default_false]
  have guard : holds (F.env_record_binds_3 (openStore typed) (address n)
      (F.env_record_decl_1 empty)) := by
    change op {} "env_record_binds" [opened s n,index n,op {} "env_record_decl" [nilV]] = yes
    rw [decl_node nil_ok]
    exact reads_env h.open_state (index_clean n) (decl_clean nil_ok) (opened_read h.alloc)
  have fresh : ¬holds (F.decl_env_record_indom_2 empty (keyOf h)) := by
    intro test
    change op {} "decl_env_record_indom" [nilV,k] = yes at test
    rw [not_bound h.key] at test
    cases test
  have saved : initStore h typed = F.env_record_write_decl_env_5
      (openStore typed) (address n) (keyOf h) mode F.undef_0 := by
    apply Subtype.ext
    change written s n k Concrete.undef = op {} "env_record_write_decl_env"
      [opened s n,index n,k,op {} "mutability_of_bool" [F.false_0.val],(F.value_prim_1 F.undef_0).val]
    rw [flag_false,fixed_binding,undefined_value,write_new h.state h.alloc h.key]
  have leaf : Paired (.expr (openStore typed) cx
      (F.spec_env_record_create_mutable_binding_1_4 (address n) (keyOf h)
        F.false_0 (F.env_record_decl_1 empty)) (F.out_void_1 (initStore h typed))) :=
    ⟨fun _ => .red_spec_env_record_create_mutable_binding_1_decl_indom _ _ _ _ _ _ _ fresh saved,
     fun _ => .red_spec_env_record_create_mutable_binding_1_decl_indom _ _ _ _ _ _ _ fresh saved⟩
  exact ⟨fun cfg => .red_spec_env_record_create_mutable_binding _ _ _ _ _ _ _ _ b guard
    (leaf.reference cfg), fun cfg => .red_spec_env_record_create_mutable_binding _ _ _ _ _ _ _ _
      b guard (leaf.execution cfg)⟩

theorem store_pair (h : Ready s cx.val k v n) (typed : Has .t_state (opened s n)) :
    Paired (.expr (initStore h typed) cx
      (F.spec_env_record_set_mutable_binding_4 (address n) (keyOf h) (valueOf h) F.throw_irrelevant_0)
      (F.out_void_1 (finalStore h typed))) := by
  let record : E .t_decl_env_record := ⟨cell k Concrete.undef,h.has_cell typed⟩
  let mode : E .t_mutability := ⟨fixedKey,.nondeletable⟩
  let old : E .t_value := ⟨Concrete.undef,Value.typed (Value.primitive (s := s) .undef)⟩
  let st := initStore h typed
  let write := F.env_record_write_decl_env_5 st (address n) (keyOf h) mode (valueOf h)
  let out := F.out_void_1 (finalStore h typed)
  have guard : holds (F.env_record_binds_3 st (address n) (F.env_record_decl_1 record)) := by
    change op {} "env_record_binds"
      [written s n k Concrete.undef,index n,op {} "env_record_decl" [cell k Concrete.undef]] = yes
    rw [decl_node (cell_clean h.key undef_clean)]
    exact reads_env h.init_state (index_clean n) (decl_clean (cell_clean h.key undef_clean))
      (written_read h.alloc _ _)
  have read : holds (F.decl_env_record_binds_4 record (keyOf h) mode old) :=
    reads_cell h.key undef_clean
  have writable : holds (F.mutability_is_mutable_1 mode) := fixed_mutable
  have same : write = finalStore h typed := Subtype.ext (write_assigned h.state h.alloc h.key h.value)
  have leaf : Paired (.expr st cx (F.spec_returns_1 (F.out_void_1 write)) out) := by
    rw [same]
    exact ⟨fun _ => .red_spec_returns _ _ _,fun _ => .red_spec_returns _ _ _⟩
  have branch : Paired (.expr st cx
      (F.spec_env_record_set_mutable_binding_1_5 (address n) (keyOf h) (valueOf h)
        F.throw_irrelevant_0 (F.env_record_decl_1 record)) out) :=
    ⟨fun cfg => .red_spec_env_record_set_mutable_binding_1_decl_mutable old mode _ _ _ _ _ _ record _
      read writable (leaf.reference cfg),
     fun cfg => .red_spec_env_record_set_mutable_binding_1_decl_mutable old mode _ _ _ _ _ _ record _
      read writable (leaf.execution cfg)⟩
  exact ⟨fun cfg => .red_spec_env_record_set_mutable_binding _ _ _ _ _ _ _ _ guard
    (branch.reference cfg), fun cfg => .red_spec_env_record_set_mutable_binding _ _ _ _ _ _ _ _
      guard (branch.execution cfg)⟩

def commandOf (h : Ready s cx.val k v n) :=
  F.spec_env_record_create_set_mutable_binding_5 (address n) (keyOf h)
    F.None_0 (valueOf h) F.throw_irrelevant_0

theorem initial_command (h : Ready s cx.val k v n) : (commandOf h).val = request n k v := by
  change op {} "spec_env_record_create_set_mutable_binding"
    [index n,k,(F.None_0 (a := .t_bool)).val,v,F.throw_irrelevant_0.val] = _
  rw [none_eq,flag_skip]
  exact node_eq r699 (five_ok (index_clean n) h.key.clean none_ok h.value.clean no_ok)

theorem bind_pair (h : Ready s cx.val k v n) (typed : Has .t_state (opened s n)) :
    Paired (.expr (openStore typed) cx (commandOf h) (F.out_void_1 (finalStore h typed))) := by
  have create := create_pair h typed
  have store := store_pair h typed
  exact ⟨fun cfg => .red_spec_env_record_create_set_mutable_binding _ _ _ _ _ _ _ _ _
    (create.reference cfg)
    (.red_spec_env_record_create_set_mutable_binding_1 _ _ _ _ _ _ _ _ (store.reference cfg)),
    fun cfg => .red_spec_env_record_create_set_mutable_binding _ _ _ _ _ _ _ _ _
      (create.execution cfg)
      (.red_spec_env_record_create_set_mutable_binding_1 _ _ _ _ _ _ _ _ (store.execution cfg))⟩

theorem bind_iff {D : Judgment → Prop} (bridge : Projects D) (h : Ready s cx.val k v n)
    (typed : Has .t_state (opened s n)) (o : Out) :
    D (.expr (openStore typed) cx (commandOf h) o) ↔ o.val = normalOut (written s n k v) emptyRV := by
  refine ⟨fun d => requested h (bridge.trace d) rfl rfl (initial_command h),?_⟩
  intro out
  have same : o = F.out_void_1 (finalStore h typed) := Subtype.ext (out.trans (void_eq h.finish).symm)
  rw [same]
  exact bridge.accept (bind_pair h typed)

end JsProof.JSCert.Typed.Invariant.Catch

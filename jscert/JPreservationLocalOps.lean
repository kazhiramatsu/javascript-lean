import JPreservationLocalCell
import JPreservationGlobalHas

/-!
Only binding modes actually created for a mutable var are used here.
In particular no claim about uninitialized immutable cells is needed.
JsCommon.v 780 and JsPrettyRules.v 2401–2468 distinguish these guards.
-/
namespace JsProof.JSCert.Typed.Invariant.Local
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

def mode (deletable : Bool) := if deletable then atom "mutability_deletable" else Catch.fixedKey

variable {free : Bool}

theorem mode_typed (free : Bool) : Has .t_mutability (mode free) := by
  cases free with
  | false => exact .nondeletable
  | true => exact has_op (.group13 .mutability_deletable_0) .nil (node_eq r310 rfl)

theorem mode_valid (free : Bool) : Mutable (mode free) := by
  cases free with
  | false => exact .inr (.inl rfl)
  | true => exact .inl rfl

theorem mode_clean (free : Bool) : (mode free).ok = true :=
  ((mode_valid free).valid (s := nilV)).1

theorem mode_eq (free : Bool) : op {} "mutability_of_bool" [flag free] = mode free := by
  apply compute_eq r313 (single_ok (Primitive.clean (.boolean _)))
  cases free <;> rfl

theorem writable (free : Bool) : op {} "mutability_is_mutable" [mode free] = yes := by
  apply compute_eq r312 (single_ok (mode_clean _))
  cases free <;> rfl

theorem ready (free : Bool) : mode free ≠ F.mutability_uninitialized_immutable_0.val := by
  have eq : F.mutability_uninitialized_immutable_0.val = atom "mutability_uninitialized_immutable" :=
    node_eq (xs := []) r314 rfl
  rw [eq]
  intro bad
  cases free
  · exact (by decide : ("mutability_nondeletable" : String) ≠
      "mutability_uninitialized_immutable") (T.node.inj bad).1
  · exact (by decide : ("mutability_deletable" : String) ≠
      "mutability_uninitialized_immutable") (T.node.inj bad).1

theorem Record.present (h : Record s l d) :
    op {} "env_record_binds" [s,l,envDecl d] = yes :=
  Catch.reads_env h.state (h.state.env_clean h.live) (Catch.decl_clean h.bindings.valid.1) h.hit

theorem Record.contains (h : Record s l d) (key : Name k) :
    op {} "decl_env_record_indom" [d,k] = yes ↔ getKey d k ≠ absent := by
  rw [compute_eq (v := flag (getKey d k != absent)) r156
    (both_ok h.bindings.valid.1 key.clean) rfl,bne]
  by_cases eq : getKey d k = absent
  · rw [(T.beq_iff _ _).mpr eq]
    exact ⟨(fun h => by cases h),fun ne => False.elim (ne eq)⟩
  · have no : (getKey d k == absent) = false := Bool.eq_false_iff.mpr
      (fun h => eq ((T.beq_iff _ _).mp h))
    rw [no]
    exact ⟨fun _ => eq,fun _ => rfl⟩

structure Cell (s l d k : T) (free : Bool) (v : T) : Prop extends Record s l d where
  value_at : getKey d k = pair (mode free) v

theorem Cell.name (h : Cell s l d k free v) : Name k := (h.lookup h.value_at).1

theorem Cell.value (h : Cell s l d k free v) : Value s v := (h.lookup h.value_at).2.2

theorem Cell.found (h : Cell s l d k free v) :
    op {} "decl_env_record_indom" [d,k] = yes :=
  (h.contains h.name).mpr (by rw [h.value_at]; exact fun eq =>
    (by decide : ("," : String) ≠ "None") (T.node.inj eq).1)

theorem Cell.binds (h : Cell s l d k free v) :
    op {} "decl_env_record_binds" [d,k,mode free,v] = yes := by
  apply compute_eq r155 (Catch.four_ok h.bindings.valid.1 h.name.clean
    (mode_clean free) h.value.clean)
  change some (flag (getKey d k == pair (mode free) v)) = some yes
  rw [(T.beq_iff _ _).mpr h.value_at]
  rfl

theorem Cell.fields (h : Cell s l d k free v)
    (read : op {} "decl_env_record_binds" [d,k,m,x] = yes) :
    m = mode free ∧ x = v := by
  have chosen := (Script.Global.tested (a := getKey d k) (b := pair m x) r155 rfl).mp read
  exact pair_args (T.node.inj (chosen.2.trans h.value_at)).2

def table (d k : T) (free : Bool) (v : T) := putKey d k (pair (mode free) v)
def storeValue (s l d k : T) (free : Bool) (v : T) := set s l d k (mode free) v

theorem Record.install (h : Record s l d) (key : Name k) (free : Bool) (val : Value s v) :
    Cell (storeValue s l d k free v) l (table d k free v) k free v :=
  ⟨h.write key (mode_valid free) val,getKey_put _ _ _ _⟩

theorem Cell.later (h : Cell s l d k free v) (next : StateOK t) (keep : Extends s t) :
    Cell t l d k free v := ⟨h.toRecord.later next keep,h.value_at⟩

end JsProof.JSCert.Typed.Invariant.Local

import JSitePreallocSlots
import JSiteArguments

/-!
The implementation fallback cannot fire. For a dynamically chosen native
error, use typing and the actual preallocation map to restrict its slot.
These facts concern the corrected production relation only.
-/
namespace JsProof.JSCert.Typed.Invariant.Preallocated
open Concrete Total Total.Heap Values Window Routing
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

def dispatch : T → Slot
  | .val (.object i) => slot i
  | _ => .unknown

theorem native {i : Nat} (x : E .t_native_error) (hit : (F.prealloc_native_error_1 x).val = loc i) :
    slot i = .prealloc_native_error := by
  change op {} "prealloc_native_error" [x.val] = _ at hit
  have ok : x.val.ok = true := single_arg (by rw [hit]; simp [loc,T.ok])
  have allowed : ∃ k, x.val = atom k ∧
      k ∈ ["native_error_eval","native_error_ref","native_error_range",
           "native_error_syntax","native_error_type","native_error_uri"] := Stored.typed x.property ok
  obtain ⟨k,eq,mem⟩ := allowed
  rw [compute_eq (v := pre ("prealloc_" ++ x.val.tag)) r405 (single_ok ok) rfl,eq] at hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> exact congrArg dispatch hit.symm

theorem disabled (p : E .t_prealloc) (enabled : holds (F.implementation_prealloc_1 p)) : False :=
  Bool.false_ne_true ((Arguments.accepts (xs:=[p.val]) (b:=false) r296 rfl).mp enabled).2

theorem wrong {k i a b} (xs : List T)
    (r : route k xs.length = some (k,xs.length,"node"))
    (other : (k == "spec_call_prealloc") = false)
    (code : op {} k xs = .node "spec_call_prealloc" [loc i,a,b]) : False := by
  have eq := (unwrap r code).1
  subst k
  exact Bool.false_ne_true (other.symm.trans (by decide))

theorem called (p : E .t_prealloc) (receiver : E .t_value) (actual : E (.seq .t_value))
    {i : Nat} {a b : T}
    (code : (F.spec_call_prealloc_3 p receiver actual).val =
      .node "spec_call_prealloc" [loc i,a,b]) : p.val = loc i :=
  (Control.triple (unwrap r655 code).2).1

theorem project {g : Judgment} {cfg i branch}
    (hit : slot i = branch) (valid : Call cfg branch g) : Call cfg (slot i) g :=
  hit.symm ▸ valid

theorem quiet (i : Nat) (a b : T) :
    ¬ Bypass (.node "spec_call_prealloc" [loc i,a,b]) :=
  Script.Global.quiet rfl

end JsProof.JSCert.Typed.Invariant.Preallocated

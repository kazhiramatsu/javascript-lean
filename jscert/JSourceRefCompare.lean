import JSourceRefResult

/-! Keeping the assignment result alone can hide a sloppy-mode store
    difference. Compare complete outcomes, including the resulting heap. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding Value
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {cx : E .t_execution_ctx} {out : E .t_out}

open JsProof.Test262

open JsProof.Test262.BoxedBrand (freshId)
variable {mode : Bool} {post : E .t_state}

variable {enabled : Bool} {call : Calls BoxedBrand.State} {i : Nat}

variable {word : Text} {st entry : E .t_state} {addr : E .t_object_loc}
  {r : E .t_ref} {a : E .t_resvalue} {v : E .t_value} {key : E .t_string}
  {b : E .t_bool} {e : E .t_ext_expr}

theorem StringRef.distinct (j : StringWrite)
    (missing : (StringIndex.base (some 70) j.text).own (.string j.word) = none) :
    StringRef.exit j mode true ≠ StringRef.exit j mode false := by
  intro same
  have first := StringRef.normal_value (mode:=mode) (enabled:=true) j (.inl rfl)
  have seen := first.symm.trans (congrArg Subtype.val same)
  cases mode with
  | false =>
    have eq := seen.trans (StringRef.normal_value j (.inr rfl))
    have written : j.after true = j.after false :=
      Subtype.ext (pair_args (T.node.inj eq).2).1
    exact StringAdd.post_changed j.heap j.name missing (x:=j.value) written
  | true =>
    have eq := seen.trans (StringRef.error_value j)
    have tag := congrArg (fun t => ((t.atN 1).atN 0).tag) eq
    change ("restype_normal" : String) = "restype_throw" at tag
    contradiction

def StringRef.Unchanged (j : StringWrite) (cfg : Input) (entry : E .t_state)
    (cx : E .t_execution_ctx) (mode : Bool) :=
  ∀ out, StringRef.Old j cfg entry cx mode out ↔
    ∃ enabled, StringRef.Run j cfg entry cx mode enabled out

theorem StringRef.stable (j : StringWrite) :
    StringWrite.stable (StringIndex.base (some 70) j.text) j.text j.word = true ↔
      StringRef.Unchanged j cfg entry cx mode := by
  rw [StringWrite.stable_iff j.size]
  change j.prior = some j.current ↔ _
  constructor
  · intro same out
    rw [StringRef.historical,same]
    simp only [StringRef.run_iff,Option.some.injEq,exists_eq_left',exists_eq_left]
  · intro h
    have old := (h _).mpr ⟨_,StringRef.total j cfg entry cx mode⟩
    obtain ⟨d,seen,eq⟩ := (StringRef.historical j).mp old
    cases d with
    | some d => rw [j.hit seen]; exact seen
    | none =>
      cases current : j.current with
      | none => exact seen
      | some d =>
        rw [current] at eq
        exact (StringRef.distinct j (j.miss seen) eq.symm).elim

theorem StringRef.compatible (j : StringWrite) :
    StringRef.Unchanged j cfg entry cx mode ↔ j.Unchanged cfg cx mode :=
  (StringRef.stable j).symm.trans j.put_iff

theorem StringRef.same_key (j : StringWrite) :
    StringRef.Unchanged j cfg entry cx mode ↔ StringGet.Unchanged cfg j.before cx j.ptr j.name :=
  (StringRef.compatible j).trans j.same_key

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringRef.distinct
#print axioms JsProof.JSCert.Source.StringRef.stable
#print axioms JsProof.JSCert.Source.StringRef.compatible
#print axioms JsProof.JSCert.Source.StringRef.same_key

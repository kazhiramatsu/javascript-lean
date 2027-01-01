import JSourceRefFrame

/-! Writing an indexed code unit and writing a fresh property have
    different effects even when both assignments return their operands. -/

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

theorem StringRef.observe (j : StringWrite)
    (run : StringRef.Run j cfg entry cx mode enabled out)
    (ok : enabled = true ∨ mode = false) (call : Calls BoxedBrand.State)
    (receiver : Objects.Value) (x : Objects.Value) :
    out.val = normalOut (j.after enabled).val (.val (.primitive j.value)) ∧
    (StringGet.Observes cfg (j.after enabled) cx j.ptr j.word x ↔
      Get call (j.world enabled) freshId (.string j.word) receiver 3 (.normal x,j.world enabled)) ∧
    (StringGet.Observes cfg (j.after enabled) cx j.ptr j.word x ↔
      StringGet.pick (StringIndex.own j.text (StringGet.table (j.setup enabled)) (.string j.word)) =
        some x) := by
  have normal := (congrArg Subtype.val ((StringRef.run_iff j).mp run).2).trans
    (StringRef.normal_value j ok)
  have next := (StringRef.next j run normal j.name j.licensed).2.2
  exact ⟨normal,next call receiver x,
    (StringGet.observes (j.layout enabled) j.name (fun _ => j.licensed)).trans
      StringGet.pick_iff.symm⟩

theorem StringRef.stored (j : StringWrite) (run : StringRef.Run j cfg entry cx mode true out)
    (call : Calls BoxedBrand.State) (receiver x : Objects.Value) :
    out.val = normalOut j.commit.val (.val (.primitive j.value)) ∧
    (StringGet.Observes cfg j.commit cx j.ptr j.word x ↔
      Get call (j.world true) freshId (.string j.word) receiver 3 (.normal x,j.world true)) ∧
    (StringGet.Observes cfg j.commit cx j.ptr j.word x ↔ x = .primitive j.value) := by
  obtain ⟨normal,both,seen⟩ := StringRef.observe j run (.inl rfl) call receiver x
  have written : StringGet.table (j.setup true) =
      (StringIndex.base (some 70) j.text).put (.string j.word) (.fresh (.primitive j.value)) := rfl
  rw [written,StringIndex.own,Object.own_put] at seen
  refine ⟨normal,both,seen.trans ?_⟩
  exact ⟨fun eq => (Option.some.inj eq).symm,fun eq => eq ▸ rfl⟩

theorem StringRef.index (j : StringWrite) (key : j.word = ByteIndex.digits i)
    (inside : i < j.text.length) :
    j.current = some (StringIndex.data j.text[i]) :=
  by rw [StringWrite.current,key]; exact StringDefine.index j.size inside

theorem StringRef.ignored (j : StringWrite) (key : j.word = ByteIndex.digits i)
    (inside : i < j.text.length) (cfg : Input) (cx : E .t_execution_ctx) (entry : E .t_state)
    (call : Calls BoxedBrand.State) (receiver x : Objects.Value) :
    let out := StringRef.exit j false false
    StringRef.Run j cfg entry cx false false out ∧
    out.val = normalOut j.before.val (.val (.primitive j.value)) ∧
    (StringGet.Observes cfg j.before cx j.ptr j.word x ↔
      Get call (StringExotic.heap j.text) freshId (.string j.word) receiver 3
        (.normal x,StringExotic.heap j.text)) ∧
    (StringGet.Observes cfg j.before cx j.ptr j.word x ↔ x = .primitive (.text [j.text[i]])) := by
  intro out
  have old := StringRef.index j key inside
  have run : StringRef.Run j cfg entry cx false false out :=
    (StringRef.run_iff j).mpr ⟨by rw [old]; rfl,rfl⟩
  obtain ⟨normal,both,seen⟩ := StringRef.observe j run (.inr rfl) call receiver x
  change _ ↔ StringGet.pick j.current = some x at seen
  rw [old] at seen
  refine ⟨run,normal,both,seen.trans ?_⟩
  exact ⟨fun eq => (Option.some.inj eq).symm,fun eq => eq ▸ rfl⟩

theorem StringRef.blocked (j : StringWrite) (key : j.word = ByteIndex.digits i)
    (inside : i < j.text.length) (cfg : Input) (cx : E .t_execution_ctx) (entry : E .t_state) :
    StringRef.Run j cfg entry cx true false (StringRef.exit j true false) ∧
    (∀ enabled out, StringRef.Run j cfg entry cx true enabled out →
      enabled = false ∧ out.val =
        done (TypeErrorBox.outHeap j.before 2) (result "throw" (Total.Heap.address 2))) := by
  have old := StringRef.index j key inside
  refine ⟨(StringRef.run_iff j).mpr ⟨by rw [old]; rfl,rfl⟩,?_⟩
  intro enabled out run
  obtain ⟨rfl,rfl⟩ := (StringRef.run_iff j).mp run
  rw [old]
  exact ⟨rfl,StringRef.error_value j⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringRef.observe
#print axioms JsProof.JSCert.Source.StringRef.stored
#print axioms JsProof.JSCert.Source.StringRef.index
#print axioms JsProof.JSCert.Source.StringRef.ignored
#print axioms JsProof.JSCert.Source.StringRef.blocked

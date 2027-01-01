import JSourceRefCompare

/-! Read the next key in the store reached by the assignment. A
    refusal in strict mode has no normal successor. Distinguish the
    TypeError allocation from the receiver store projected by Set. -/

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

theorem StringRef.set_iff (j : StringWrite) (call : Calls BoxedBrand.State) :
    StringRef.Run j cfg entry cx mode enabled out ↔
      Objects.Set call (StringExotic.heap j.text) freshId (.string j.word) (.primitive j.value)
        (.object freshId) 3 (.normal enabled,j.world enabled) ∧
      out = StringRef.exit j mode enabled := by
  rw [StringRef.run_iff,(j.set call).1]
  simp [Prod.mk.injEq]
  exact fun _ eq => congrArg j.world eq

theorem StringRef.strict_iff (j : StringWrite) (call : Calls BoxedBrand.State) :
    StringRef.Run j cfg entry cx true enabled out ↔
      strictSet call (StringExotic.heap j.text) freshId (.string j.word) (.primitive j.value)
        (.object freshId) 3 = some (j.assigned enabled,j.world enabled) ∧
      out = StringRef.exit j true enabled := by
  rw [StringRef.run_iff,(j.set call).2]
  apply and_congr_left'
  cases enabled <;> cases j.current.isNone <;> simp [StringWrite.assigned]

theorem StringRef.normal_iff (j : StringWrite) {x : Objects.Value} :
    (StringRef.exit j mode enabled).val = normalOut post.val (.val x) ↔
      (enabled = true ∨ mode = false) ∧ post = j.after enabled ∧ x = .primitive j.value := by
  constructor
  · intro eq
    have ok : enabled = true ∨ mode = false := by
      by_cases yes : enabled = true ∨ mode = false
      · exact yes
      obtain ⟨rfl,rfl⟩ : enabled = false ∧ mode = true := by
        cases enabled <;> cases mode <;> simp_all
      have tag := congrArg (fun t => ((t.atN 1).atN 0).tag)
        (eq.symm.trans (StringRef.error_value j))
      change ("restype_normal" : String) = "restype_throw" at tag
      contradiction
    obtain ⟨store,value⟩ := StringGet.determined (eq.symm.trans (StringRef.normal_value j ok))
    exact ⟨ok,Subtype.ext store,value⟩
  · rintro ⟨ok,rfl,rfl⟩
    exact StringRef.normal_value j ok

theorem StringRef.next (j : StringWrite) (run : StringRef.Run j cfg entry cx mode enabled out)
    {x : Objects.Value} (ok : out.val = normalOut post.val (.val x))
    (name : Text.Valid word) (licensed : StringExotic.available word = true) :
    x = .primitive j.value ∧ post = j.after enabled ∧
    ∀ call : Calls BoxedBrand.State, ∀ receiver observed,
      StringGet.Observes cfg post cx j.ptr word observed ↔
      Get call (j.world enabled) freshId (.string word) receiver 3 (.normal observed,j.world enabled) := by
  rw [((StringRef.run_iff j).mp run).2,StringRef.normal_iff] at ok
  refine ⟨ok.2.2,ok.2.1,?_⟩
  rw [ok.2.1]
  intro call receiver observed
  exact StringGet.fidelity (p:=j.setup enabled) (StringReject.created j.valid j.size)
    (j.layout enabled) name (fun _ => licensed) call receiver

theorem StringRef.strict_failure (j : StringWrite) (call : Calls BoxedBrand.State)
    (run : StringRef.Run j cfg entry cx true false out) :
    strictSet call (StringExotic.heap j.text) freshId (.string j.word) (.primitive j.value)
      (.object freshId) 3 = some (.typeError,StringExotic.heap j.text) ∧
    out.val = done (TypeErrorBox.outHeap j.before 2) (result "throw" (Total.Heap.address 2)) ∧
    ∀ post : E .t_state, ∀ x : Objects.Value, out.val ≠ normalOut post.val (.val x) := by
  obtain ⟨failure,rfl⟩ := (StringRef.strict_iff j call).mp run
  refine ⟨failure,StringRef.error_value j,?_⟩
  intro post x normal
  rcases ((StringRef.normal_iff j).mp normal).1 with h | h <;> cases h

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringRef.set_iff
#print axioms JsProof.JSCert.Source.StringRef.strict_iff
#print axioms JsProof.JSCert.Source.StringRef.normal_iff
#print axioms JsProof.JSCert.Source.StringRef.next
#print axioms JsProof.JSCert.Source.StringRef.strict_failure

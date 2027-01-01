import JExecutionEraseChain
import JEraseCases

/-! A reachable *rule interface*, not a reachability claim about a
particular source program. The continuation is a whole pending
judgment. The proof never supplies an arbitrary result for the child. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Erasure.Repaired
open Concrete Typed Values


def intZero : E .t_int := ⟨.z 0,.integer 0⟩
def minusZero : E .t_number := ⟨num .negZero,.number _⟩

def checking (s : State) (c : Context) (o : Outcome) : Judgment :=
  .expr s c (F.spec_call_array_new_single_3_3 location minusZero (F.ret_2 s intZero)) o

def writing (s : State) (c : Context) (o : Outcome) : Judgment :=
  .expr s c (F.spec_call_array_new_single_4_2 location intZero) o

def rejecting (s : State) (c : Context) (o : Outcome) : Judgment :=
  .expr s c (F.spec_error_1 F.native_error_range_0) o

theorem zeroSlots :
    Accept "object_loc" location ∧ Accept "int" intZero ∧ Accept "number" minusZero := by
  have a : (loc 0).ok = true := by simp [loc,T.ok]
  have b : (T.z 0).ok = true := by simp [T.ok]
  have c : (num .negZero).ok = true := (payload_literal (.number .negZero)).1
  simp (disch := decide) only [Accept,location,intZero,minusZero,sortOK,misses,a,b,c]
  exact ⟨rfl,rfl,rfl⟩

theorem ctorUse {s : State} {c : Context} {o : Outcome}
    (hs : Accept "state" s) (hc : Accept "execution_ctx" c) (ho : Accept "out" o) :
    ZeroUse (checking s c o) [writing s c o] :=
  .red_spec_call_array_new_single_number_correct s s c location minusZero intZero o
    rfl rfl hs hs hc zeroSlots.1 zeroSlots.2.2 zeroSlots.2.1 ho

def requestTag : Judgment → String
  | .expr _ _ e _ => e.val.tag
  | _ => ""

theorem writeTag (s : State) (c : Context) (o : Outcome) :
    requestTag (writing s c o) = "spec_call_array_new_single_4" := by
  change (op {} "spec_call_array_new_single_4" [loc 0,.z 0]).tag = _
  have a : (loc 0).ok = true := by simp [loc,T.ok]
  have b : (T.z 0).ok = true := by simp [T.ok]
  simp only [op,a,b,List.all_cons,List.all_nil]
  rfl

theorem errorTag (s : State) (c : Context) (o : Outcome) :
    requestTag (rejecting s c o) = "spec_error" := by
  change (op {} "spec_error" [atom "native_error_range"]).tag = _
  simp only [op,atom,T.ok,List.all_cons,List.all_nil]
  rfl

theorem distinctRequests (s : State) (c : Context) (o : Outcome) :
    writing s c o ≠ rejecting s c o := by
  intro eq
  have tags := congrArg requestTag eq
  rw [writeTag,errorTag] at tags
  contradiction

/-- For the same *input and claimed reply*, the original guard selects
a RangeError child. The repaired step selects a different write child.
The mapped raw rule also requires that write child in exactly that state. -/
theorem differentChildren (cfg : Input) {s : State} {c : Context} {o : Outcome}
    (hs : Accept "state" s) (hc : Accept "execution_ctx" c) (ho : Accept "out" o) :
    Typed.Applies cfg (checking s c o) [rejecting s c o] ∧
    Execution.Applies cfg (checking s c o) [writing s c o] ∧
    RawZero cfg (erase (checking s c o)) [erase (writing s c o)] ∧
    writing s c o ≠ rejecting s c o := by
  obtain ⟨signed,raw⟩ := (ctorUse hs hc ho).projects cfg
  exact ⟨.useFamily30 (.red_spec_call_array_new_single_number_incorrect s s c location
    minusZero intZero o actual_mismatch.2),signed.execution cfg,raw,distinctRequests s c o⟩

theorem installed (cfg : Input) :
    let s := F.state_initial_0
    let c := F.execution_ctx_initial_1 F.false_0
    let o := finish s (F.value_object_1 location)
    Execution.Open cfg (fun x => x = writing s c o) (checking s c o) ∧
    RawZero cfg (erase (checking s c o)) [erase (writing s c o)] := by
  have p : Payload (loc 0) := ⟨by simp [loc,T.ok], by exact (by decide : "" ≠ "res"),fun _ => nofun⟩
  have ok : Payload (F.value_object_1 location).val := by
    rw [show (F.value_object_1 location).val = loc 0 from p.value_object]
    exact p
  have r := differentChildren cfg initialState_accept initialContext_accept
    (accepted_exit initialState_accept ok)
  refine ⟨.infer r.2.1 ?_,r.2.2.1⟩
  intro j hj
  exact .hole (List.mem_singleton.mp hj)

end JsProof.JSCert.Erasure.Repaired

#print axioms JsProof.JSCert.Erasure.Repaired.zeroSlots
#print axioms JsProof.JSCert.Erasure.Repaired.ctorUse
#print axioms JsProof.JSCert.Erasure.Repaired.writeTag
#print axioms JsProof.JSCert.Erasure.Repaired.errorTag
#print axioms JsProof.JSCert.Erasure.Repaired.distinctRequests
#print axioms JsProof.JSCert.Erasure.Repaired.differentChildren
#print axioms JsProof.JSCert.Erasure.Repaired.installed

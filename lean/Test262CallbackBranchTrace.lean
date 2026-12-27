import Test262CallbackBranchFlow

/-! A call event in a completed invocation of the generic array algorithm
has a callback execution derivation at the heap immediately after the
property read. Setup, getter, body and result storage remain distinct. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BranchScripts
open Objects ArrayCallback CallbackScripts

private theorem normal_next {S A B : Type} {source : Option (Outcome S A)}
    {k : A → Heap S → Option (Outcome S B)} {v : B} {t : Heap S}
    (ok : (source.bind fun x => Outcome.bind x k) = some (.normal v,t)) :
    ∃ a u, source = some (.normal a,u) ∧ k a u = some (.normal v,t) := by
  obtain ⟨⟨result,u⟩,done,tail⟩ := Assign.bind_some_iff.mp ok
  cases result with
  | normal a => exact ⟨a,u,done,tail⟩
  | _ => cases tail

theorem same_request {S : Type} {a : Ops S} {r : Request} {q : Loop S} {h t : Heap S}
    (ok : prepare a h r = some (.normal q,t)) : q.ops = a ∧ q.request = r := by
  unfold prepare at ok
  obtain ⟨i,_,_,rest⟩ := normal_next ok
  obtain ⟨_,_,_,tail⟩ := normal_next rest
  obtain ⟨n,_,_,ready⟩ := normal_next tail
  unfold ArrayCallback.ready at ready
  split at ready
  · cases alloc : r.method.allocation (ArraySearch.toLength n) with
    | none =>
      rw [alloc] at ready
      cases ready
      exact ⟨rfl,rfl⟩
    | some size =>
      rw [alloc] at ready
      obtain ⟨⟨result,u⟩,_,done⟩ := Assign.map_some ready
      cases result with
      | normal target => cases done; exact ⟨rfl,rfl⟩
      | _ => cases done
  · cases ready

variable {functions : Table} {request : Request} {h : Realm} {tr : Trail State}
  {event : Event} {call : Invocation} {id : ObjectId} {code : Callback}

theorem body_at_event (finished : Executes (CallbackScripts.ops functions) h request tr)
    (logged : event ∈ tr.events) (called : event.call = some call)
    (target : call.callback = .object id) (known : lookupCode functions id = some code) :
    ∃ prior result, invokeCallback functions prior call = some result ∧
      Executed code prior id call result := by
  cases finished with
  | typeError | thrown => cases logged
  | ready prep steps =>
    obtain ⟨prior,result,ran⟩ := steps.called logged called
    rw [(same_request prep).1] at ran
    change invokeCallback functions prior call = some result at ran
    refine ⟨prior,result,ran,callback_iff.mp ?_⟩
    rwa [known_callback target known] at ran

theorem body_throws {prior final : Realm} {error : V}
    (target : call.callback = .object id) (known : lookupCode functions id = some code)
    (ran : Runs ⟨code.params,call⟩ (SearchEffects.note prior id call.thisArg)
      code.body (some (.throwValue error)) final) :
    invokeCallback functions prior call = some (.throwValue error,final) := by
  rw [known_callback target known]
  exact callback_iff.mpr ⟨_,ran,rfl⟩

theorem body_return {prior final : Realm} {value : V}
    (target : call.callback = .object id) (known : lookupCode functions id = some code)
    (ran : Runs ⟨code.params,call⟩ (SearchEffects.note prior id call.thisArg)
      code.body (some (.normal value)) final) :
    invokeCallback functions prior call = some (.normal value,final) := by
  rw [known_callback target known]
  exact callback_iff.mpr ⟨_,ran,rfl⟩

theorem body_falloff {prior final : Realm}
    (target : call.callback = .object id) (known : lookupCode functions id = some code)
    (ran : Runs ⟨code.params,call⟩ (SearchEffects.note prior id call.thisArg)
      code.body none final) :
    invokeCallback functions prior call = some (.normal .undef,final) := by
  rw [known_callback target known]
  exact callback_iff.mpr ⟨_,ran,rfl⟩

end JsProof.Test262.BranchScripts

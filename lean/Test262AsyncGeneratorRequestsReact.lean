import Test262AsyncGeneratorRequestsEngine

/-!
No callback may reorder pending requests. Only an outer fulfillment handler in the reentrant program can issue a new request, and it does so through the very same submit operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorRequests
theorem actor_ordered {s : Actor} (ok : s.stream.Ordered) (fresh : Nat) (role : Role) :
    (nextWatch fresh s role).1.stream.Ordered := by
  cases role with
  | simple | reentrant => exact ok
  | early => exact ok.submit _

theorem callback_ordered {s : Actor} (ok : s.stream.Ordered) (fresh child : Nat)
    (client : Expect) (v : Async.Value) (done : Bool) :
    (callback fresh s child client v done).1.stream.Ordered := by
  unfold callback
  dsimp only
  cases passed (client.role.tests s.stream.marked) with
  | false => exact ok
  | true =>
    let pre := (s.log.read client.request v done).append (client.role.tests s.stream.marked)
    let tests := client.watch.tests (pre.order+1) v done
    let ready := Actor.mk s.stream {(pre.append tests) with order := pre.order+1}
    change (if passed tests then
      ((nextWatch fresh ready client.role).1,
        (nextWatch fresh ready client.role).2 ++ [.settle child Async.unitResult])
      else mismatch ready child).1.stream.Ordered
    cases passed tests with
    | false => exact ok
    | true => exact actor_ordered (s := ready) ok fresh client.role

theorem selected_ordered {s : Actor} (ok : s.stream.Ordered) (cap : Nat) (sel : SelectionJob)
    (rest : List SelectionJob) (v : Async.Value) (done : Bool) :
    (selected s cap sel rest v done).1.stream.Ordered := by
  unfold selected
  dsimp only
  cases passed (sel.tests v s.stream.counter) <;> exact ok

theorem dispatch_ordered {s t : Actor} {ops : Ops} {job : Job} {fresh : Nat}
    (next : dispatch fresh s job = some (t,ops)) (ok : s.stream.Ordered) :
    t.stream.Ordered := by
  obtain ⟨tag,r⟩ := job
  cases tag with
  | resume slot request =>
    rw [dispatch] at next
    obtain ⟨⟨_,_⟩,resumed,next⟩ := AsyncEdge.bind_some next
    cases next
    exact ok.resume resumed
  | callback child client =>
    rw [dispatch] at next
    obtain ⟨⟨v,done⟩,_,next⟩ := AsyncEdge.bind_some next
    have eq : (callback fresh s child client v done).1 = t :=
      congrArg Prod.fst (Option.some.inj next)
    rw [← eq]
    exact callback_ordered ok _ _ _ _ _
  | awaitValue cap sel rest =>
    rw [dispatch] at next
    obtain ⟨⟨v,done⟩,_,next⟩ := AsyncEdge.bind_some next
    have eq : (selected s cap sel rest v done).1 = t :=
      congrArg Prod.fst (Option.some.inj next)
    rw [← eq]
    exact selected_ordered ok _ _ _ _ _
  | collect =>
    rw [dispatch] at next
    obtain ⟨_,_,next⟩ := AsyncEdge.bind_some next
    cases next; exact ok
  | finish => cases next; exact ok

end JsProof.Test262.AsyncGeneratorRequests

import Test262ClassFactory

/-!
Conservation of class origins across all pre-assertion heap effects.
A checked exception necessarily came from one of the two generated
classes. A different realm's error constructor cannot be substituted.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Factory
open Values Objects

theorem Program.Ready.origins {p : Program} {w} (ok : p.Ready w) :
    ∃ i j, i < j ∧ w.origins = [(j,p.second.domain),(i,p.first.domain)] := by
  obtain ⟨i,mid,j,one,two,lt,_,_⟩ := ok
  refine ⟨i,j,lt,?_⟩
  rw [two.2.2.1,one.2.2.1]

theorem from_two {i j : ObjectId} {a b : Domain} {owner domain}
    (found : lookup owner [(j,b),(i,a)] = some domain) :
    (owner = i ∧ domain = a) ∨ (owner = j ∧ domain = b) := by
  rw [lookup] at found
  split at found
  · rename_i eq
    exact .inr ⟨eq,(Option.some.inj found).symm⟩
  · rw [lookup] at found
    split at found
    · rename_i eq
      exact .inl ⟨eq,(Option.some.inj found).symm⟩
    · cases found

theorem Program.success.thrown {p : Program} {pre e q post}
    (ok : p.success) (atCmd : p.commands = pre ++ .throws e q :: post) :
    ∃ before d after domain i j, i < j ∧ Denied before e q domain after ∧
      Fresh.Selected q before.state d ∧ d.state = after.state ∧
      ((d.closure.ctx.owner = i ∧ domain = p.first.domain) ∨
       (d.closure.ctx.owner = j ∧ domain = p.second.domain)) := by
  obtain ⟨start,_,_,initial,run⟩ := ok
  obtain ⟨i,j,lt,origins⟩ := initial.origins
  rw [atCmd] at run
  obtain ⟨before,_,domain,after,_,_,denied,_,_,stable⟩ := run.at_throws
  obtain ⟨d,chosen,origin,state⟩ := denied.callee
  rw [stable,origins] at origin
  exact ⟨before,d,after,domain,i,j,lt,denied,chosen,state,from_two origin⟩

theorem Program.wrong_realm {p : Program} {pre realm q post}
    (place : p.commands = pre ++ .throws (.realm realm) q :: post)
    (first : realm ≠ p.first.domain) (second : realm ≠ p.second.domain) : ¬p.success := by
  intro ok
  obtain ⟨_,_,_,_,_,_,_,bad,_,_,origin⟩ := ok.thrown place
  cases origin with
  | inl h => exact first (bad.constructor.trans h.2)
  | inr h => exact second (bad.constructor.trans h.2)

theorem Denied.enforces_domain {w e q actual after} (ok : Denied w e q actual after)
    {d : Fresh.Dispatch} {other}
    (selected : q.select w.state = some d)
    (registered : lookup d.closure.ctx.owner w.origins = some other) :
    other = actual := by
  obtain ⟨got,picked,origin,_⟩ := ok.callee
  obtain ⟨id,ready,method,next,base,found,funval,recvr,args⟩ := picked
  have chosen : q.select w.state = some got := by
    rw [Fresh.Call.select,base]
    change (publicMethod ready.heap id q.key >>= fun key =>
      lookup key ready.functions >>= fun method =>
      Fresh.rebound ready id q.rebind >>= fun pair =>
      Fresh.evalArgs pair.2 q.args >>= fun call =>
      some (Fresh.Dispatch.mk method pair.1 call.1 call.2)) = _
    rw [found]
    change (lookup method ready.functions >>= fun method =>
      Fresh.rebound ready id q.rebind >>= fun pair =>
      Fresh.evalArgs pair.2 q.args >>= fun call =>
      some (Fresh.Dispatch.mk method pair.1 call.1 call.2)) = _
    rw [funval]
    change (Fresh.rebound ready id q.rebind >>= fun pair =>
      Fresh.evalArgs pair.2 q.args >>= fun call =>
      some (Fresh.Dispatch.mk got.closure pair.1 call.1 call.2)) = _
    rw [recvr]
    change (Fresh.evalArgs next q.args >>= fun call =>
      some (Fresh.Dispatch.mk got.closure got.receiver call.1 call.2)) = _
    rw [args]
    rfl
  cases Option.some.inj (selected.symm.trans chosen)
  exact Option.some.inj (registered.symm.trans origin)
end JsProof.Test262.Classes.Factory

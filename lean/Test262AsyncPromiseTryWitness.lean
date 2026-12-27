import Test262AsyncPromiseTryPost

/-!
These all-input checks use the actual interpreter and full helper paths. The async reaction that inspects the error runs after both the relay and the assimilation job.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseTry
def argumentProgram (args expected : List Async.Value) : File :=
  ⟨.base,args,.arguments expected,.direct⟩

theorem argumentProgram_iff (args expected : List Async.Value) :
    (argumentProgram args expected).check = true ↔ args = expected := by
  constructor
  · intro ok
    obtain ⟨_,success⟩ := File.check_iff _ |>.mp ok
    exact success.args rfl rfl
  · intro same
    subst expected
    have ready := (checkArgs_iff args args).mpr rfl
    unfold argumentProgram
    rw [File.check,File.run,File.launch,invoke]
    dsimp only
    rw [call,callback,ready]
    rfl

def throwProgram (args : List Async.Value) : File :=
  ⟨.base,args,.raiseTest,.throws⟩

theorem throwProgram_checked (args : List Async.Value) : (throwProgram args).check = true := by
  rfl

theorem throwProgram_history (args : List Async.Value) :
    ∃ last, (throwProgram args).Success last ∧
      last.context.invocation.returned = .rejected (.testError 3) ∧
      last.jobs.map (event last.context) =
        [(.relay,.rejected (.testError 3)),(.assimilate,Async.unitResult),
         (.check,.rejected (.testError 3)),(.forwarding,Async.unitResult),(.notice,Async.unitResult)] ∧
      ∀ s, (throwProgram args).launch = some ⟨last.context,s⟩ →
        ∀ fuel, (∃ u, (engine (throwProgram args) last.context).run s fuel = some u) ↔ 5 ≤ fuel := by
  obtain ⟨last,done⟩ := (File.check_iff _).mp (throwProgram_checked args)
  obtain ⟨s,start,_⟩ := done.1.synchronous
  obtain ⟨_,_,call,_⟩ := start.synchronous
  obtain ⟨_,actual,_⟩ := call
  have reason : last.context.invocation.returned = .rejected (.testError 3) := by
    exact (congrArg Prod.fst actual).symm
  refine ⟨last,done,reason,?_,?_⟩
  · rw [done.post.dispatch,expected,reason]
    rfl
  · intro _ launch fuel
    exact done.budget launch fuel

end JsProof.Test262.AsyncPromiseTry

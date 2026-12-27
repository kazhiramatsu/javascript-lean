import Test262AsyncPromiseIterRead
import Test262AsyncPromiseIterOrder

/-!
Source certificates for the async Script host. Every checked file ran
one branch and the final reaction in sequence, selected a nonempty assertion list and signaled
once. The runtime branch with a failed iterator preserves the saved error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseIter
open Values

theorem File.rejection {f : File} {why : Failure} {log : Trace}
    (input : Prepared f.input ⟨.error why,log⟩) (ok : f.check = true) :
    invoke f.op ⟨.error why,log⟩ = some ⟨rejectedState why,.ok 0⟩ ∧
    f.run = some (delivered (.rejected why.value) .verified) ∧
    ∃ test tests, f.rejected = .verify test tests ∧
      ∀ t ∈ test :: tests, t.inspect log [] (.rejected why.value) = some true := by
  have prepared := (prepare_iff _ _).mpr input
  have selected := (rejected_iff (f := f) prepared).mp ok
  refine ⟨(reject_returns _ _ _).1,?_,(listener_iff _ _ _ _).mp selected⟩
  unfold run
  rw [prepared]
  change (f.start ⟨.error why,log⟩ >>= fun first => drain f log first [.inspect,.report]) = _
  rw [start_eq]
  change (launch f.op (.error why) >>= fun first => drain f log first [.inspect,.report]) = _
  rw [launch_rejected]
  change drain f log (queued (.rejected why.value)) [.inspect,.report] = _
  rw [two_jobs]
  change (f.rejected.evaluate log [] (.rejected why.value)).map (delivered (.rejected why.value)) = _
  rw [selected]
  rfl

theorem File.custom_rejection {f : File} {it : Custom} (subject : f.input = .iterator it)
    (ok : f.check = true) (initial : Counters) :
    ∃ log, Prepared f.input ⟨.error .saved,log⟩ ∧
      initial.apply log = ⟨initial.calls + it.writes,initial.returned⟩ ∧
      countEvent .returnGet log = 0 ∧ countEvent .failHost log = 0 ∧
      f.run = some (delivered (.rejected Failure.saved.value) .verified) := by
  obtain ⟨_,_,formed⟩ := custom_abrupt it
  have prepared := (prepare_iff _ _).mp formed
  obtain ⟨_,state,closed,quiet⟩ := custom_effects it initial prepared
  rw [← subject] at prepared
  exact ⟨_,prepared,state,closed,quiet,(rejection prepared ok).2.1⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts f last, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧ f.Success last

theorem pass {src header body : String} {ts : Tokens} {f : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some f) (ok : f.check = true)
    (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨last,done⟩ := f.check_iff.mp ok
  exact ⟨ts,f,last,lexedWith lexAll bind comment tokens strict,parsed,done⟩

theorem Pass.checked {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts f, LexedWith lexAll strict effective ts ∧ parse ts = some f ∧ f.check = true := by
  obtain ⟨ts,f,last,lex,parsed,done⟩ := ok
  exact ⟨ts,f,lex,parsed,f.check_iff.mpr ⟨last,done⟩⟩

theorem Pass.completed {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts f last a s first r test tests,
      LexedWith lexAll strict effective ts ∧ parse ts = some f ∧ f.Success last ∧
      Prepared f.input a ∧ invoke f.op a = some ⟨s,.ok 0⟩ ∧
      f.start a = some first ∧ first.inspected = none ∧ first.notices = [] ∧
      Runs f a.effects first ((List.range a.count).map Phase.item ++ [.inspect,.report]) last ∧
      last.received.length = a.count ∧ last.inspected = some r ∧
      f.callback r = .verify test tests ∧
      (∀ t ∈ test :: tests, t.inspect a.effects last.received r = some true) ∧
      last.ledger.queue = [] ∧ last.ledger.unhandled = [] ∧ last.notices = [true] := by
  obtain ⟨ts,f,last,lex,parsed,done⟩ := ok
  obtain ⟨a,s,first,r,test,tests,prepared,call,_,rest⟩ := done.post
  exact ⟨ts,f,last,a,s,first,r,test,tests,lex,parsed,done,prepared,call,rest⟩

end JsProof.Test262.AsyncPromiseIter

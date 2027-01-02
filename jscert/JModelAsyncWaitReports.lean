import JModelAsyncWaitExchange

/-!
The worker's actual output supplies the initial mailbox. Recover the
checked list from a finite complete exchange and expose the same
checks on every other complete exchange.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitReports
open Test262 Test262.AtomicAgent
open Values (Text)
open Flow.Linear (machine)
open AsyncWaitExchange (Completed FinalNotice)
variable {xs checks : List Text} {post : Notice} {es : List AtomicAgent.Event} {s : Mail}

structure Reports (xs checks : List Text) (post : Notice) : Prop where
  used : checks ≠ []
  trace : ∃ es t, Completed xs checks es t
  notify : FinalNotice (some post)

theorem reports_iff :
    Reports xs checks post ↔ xs = checks ∧ checks ≠ [] ∧ CorrectNotice (some post) := by
  constructor
  · exact fun x => ⟨AsyncWaitExchange.complete_iff.mp x.trace,x.used,
      AsyncWaitExchange.notice.mp x.notify⟩
  · exact fun ⟨eq,used,last⟩ => ⟨used,AsyncWaitExchange.complete_iff.mpr eq,
      AsyncWaitExchange.notice.mpr last⟩

theorem delivered (h : Reports xs checks post)
    (ran : Flow.Runs machine (AsyncWaitMail.walk es) (initial xs) () s)
    (left : Finished s) : Completed xs checks es s := by
  exact ⟨ran,AsyncWaitExchange.finish_iff.mpr ⟨left,
    (received_all (AsyncWaitMail.walk_iff.mp ran) left).trans (reports_iff.mp h).1⟩⟩

theorem extend (h : Reports xs checks post)
    (ran : Flow.Runs machine (AsyncWaitMail.walk es) (initial xs) () s) :
    ∃ more t, Flow.Runs machine (AsyncWaitMail.walk more) s () t ∧
      Completed xs checks (es ++ more) t := by
  obtain ⟨more,t,tail,done⟩ := AsyncWaitExchange.extend ran
  exact ⟨more,t,tail,delivered h done.trace (AsyncWaitExchange.finish_iff.mp done.reports).1⟩

end JsProof.JSCert.Registered.AsyncWaitReports

import JModelAsyncWaitExchange
import JModelAsyncWaitWorker

/-!
Both the synchronous and asynchronous scripts use this protocol.
A concrete observation uses reports read from the mailbox, rather
than comparing the worker's predicted message list to an oracle.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitSession
open Test262 Test262.AtomicAgent
open AsyncWaitExchange (Completed FinalNotice)
open Flow.Linear (machine)
open Values (Text)
variable {v : View} {async : Bool} {body : Body} {out : Summary} {word : Nat}
  {messages : List Text} {post : Option Notice} {events : List AtomicAgent.Event} {last : Mail}

structure Trial (async : Bool) (v : View) (body : Body) (messages : List Text)
    (post : Option Notice) (out : Summary) (word : Nat) (events : List AtomicAgent.Event)
    (last : Mail) : Prop where
  worker : Flow.Runs machine (AsyncWaitWorker.work async v body) 0 out word
  mailbox : Completed out.messages messages events last
  notify : FinalNotice post

def Seen (async : Bool) (v : View) (body : Body) (messages : List Text)
    (post : Option Notice) (out : Summary) :=
  ∃ word events last, Trial async v body messages post out word events last

theorem seen_iff : Seen async v body messages post out ↔
    Executed async v body out ∧ out.messages = messages ∧ CorrectNotice post := by
  constructor
  · rintro ⟨_,_,_,ok⟩
    exact ⟨(AsyncWaitWorker.work_iff.mp ok.worker).1,(AsyncWaitExchange.received ok.mailbox).1,
      AsyncWaitExchange.notice.mp ok.notify⟩
  · rintro ⟨worker,same,notice⟩
    obtain ⟨events,t,run⟩ := AsyncWaitExchange.complete_iff.mpr same
    exact ⟨_,events,t,AsyncWaitWorker.work_iff.mpr ⟨worker,rfl⟩,run,AsyncWaitExchange.notice.mpr notice⟩

theorem resume (h : Seen async v body messages post out)
    (before : Flow.Runs machine (AsyncWaitMail.walk events) (initial out.messages) () last) :
    ∃ word rest t, Flow.Runs machine (AsyncWaitMail.walk rest) last () t ∧
      Trial async v body messages post out word (events ++ rest) t := by
  obtain ⟨word,_,_,ok⟩ := h
  have eq := (AsyncWaitExchange.received ok.mailbox).1
  obtain ⟨rest,t,run,done⟩ := AsyncWaitExchange.extend before
  cases eq
  exact ⟨word,rest,t,run,ok.worker,done,ok.notify⟩

theorem joined (ok : Trial async v body messages post out word events last) (little : Bool) :
    sent events = messages ∧ last.received = messages ∧
      ∃ heap, Together v.format (v.data little) (v.counter little)
        (timeline v out.accesses events) Objects.DataViews.zeros heap ∧
      (v.counter little).read heap = 1 ∧ (v.data little).read heap = word := by
  have run := AsyncWaitMail.walk_iff.mp ok.mailbox.trace
  have done := (AsyncWaitExchange.finish_iff.mp ok.mailbox.reports).1
  have executed := (AsyncWaitWorker.work_iff.mp ok.worker).1
  obtain ⟨heap,effect,data,bit,_⟩ := executed.shared little run done (executed.timeline run done)
  obtain ⟨k,serial,_,result⟩ := AsyncWaitWorker.serial ok.worker little
  obtain ⟨_,received,printed⟩ := AsyncWaitExchange.received ok.mailbox
  rw [serial.exact] at data
  exact ⟨printed,received,heap,effect,bit,data.trans result⟩

end JsProof.JSCert.Registered.AsyncWaitSession

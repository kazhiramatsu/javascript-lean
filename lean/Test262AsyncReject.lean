import Test262AsyncRejectRead
import Test262AsyncRejectCorrect

/-!
A whole-source proof retains the causal order from the first rejection
to the same object at the observer and the terminal generator request.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.AsyncReject
open AsyncDelegate (Frame Client Machine Tag Step Stored completeCell secondChecks nextCompleted)

def observerJobs : Listener → List Tag
  | .separate => [.first,.recover,.second,.report]
  | .inlineThen _ => [.first,.second,.recover,.report]

def firstCheck (l : Listener) (depth : Nat) : Nat :=
  match l with
  | .separate => depth+2
  | .inlineThen _ => depth+1

def tag (x : Step) := x.job.map Prod.fst

theorem reaction_order (src : Source) (l : Listener) :
    (plan src l true).filterMap tag =
      List.replicate src.links.length Tag.resume ++ observerJobs l := by
  cases src with
  | via p => cases p <;> cases l <;> rfl
  | _ => cases l <;> rfl

def handlerTag (l : Listener) : Tag :=
  match l with
  | .separate => .recover
  | .inlineThen _ => .first

def reaction : Nat → List AsyncDelegate.Job → Option AsyncDelegate.Job
  | 0,_ | _+1,[] => none
  | n+1,x::xs => if n = 0 then some x else reaction n xs

theorem handler_receives (src : Source) (l : Listener) :
    reaction (firstCheck l src.links.length) ((plan src l true).filterMap Step.job) =
      some (handlerTag l,.rejected reason) := by
  cases src with
  | via p => cases p <;> cases l <;> rfl
  | _ => cases l <;> rfl

structure Post (p : Program) (f : Frame) (c : Client) (s t : Machine) : Prop where
  execution : Execution p f c s t
  invocation : f = active p
  assertions : p.Contract
  privateKeys : AsyncDelegate.recheck p.form f.selected.checked = true
  connected : Chain p.source.first p.source.links p.source.outer
  effects : (p.source.trace reason).filterMap Event.notified =
    (p.source.first,reason) :: p.source.links.map (fun k => (k.output,reason))
  stopped : (p.source.trace reason).any Event.escaped = false
  closure : (p.source.trace reason).filter Event.close =
    (match p.source with | .via .array _ => [.readReturn] | _ => [])
  order : (plan p.source p.listener true).filterMap tag =
    List.replicate p.source.links.length Tag.resume ++ observerJobs p.listener
  received : reaction (firstCheck p.listener p.source.links.length)
    ((plan p.source p.listener true).filterMap Step.job) = some (handlerTag p.listener,.rejected reason)
  again : nextCompleted (closed f) = some (completeCell,closed f)
  second : c.second = secondChecks completeCell
  notifications : (plan p.source p.listener true).filterMap (report p.listener) = [Async.undef]
  fifo : ∃ added, (plan p.source p.listener true).filterMap Step.job = s.tasks.queue ++ added ∧
    Async.Change s.tasks t.tasks added
  complete : Stored t.tasks 0 (receipts p.source p.listener true)
  drained : AsyncDelegate.clean t

theorem effects {p : Program} {f : Frame} {c : Client} {s t : Machine}
    (run : Execution p f c s t) : Post p f c s t := by
  obtain ⟨invoked,contract,ok⟩ := run.passed
  have queue := run.ran.fifo run.delivered.1.2.1
  have final := run.final
  rw [ok] at queue final
  have seen := run.observed
  rw [result,contract.2] at seen
  refine ⟨run,invoked,contract,?_,p.source.connected,p.source.order _,p.source.stopped _,
    p.source.closed _,reaction_order _ _,handler_receives _ _,rfl,?_,notifications _ _ true,
    queue,final.exact,run.delivered.1⟩
  · rw [invoked]
    exact AsyncDelegate.checked_again _
  · cases seen; rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Passes

theorem pass {src header body : String} {tokens : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok tokens) (parsed : parse tokens = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨tokens,p,lexedWith lexAll bind comment tokenized strict,parsed,p.check_iff.mp checked⟩

theorem Pass.effects {strict : Bool} {source : String} (h : Pass strict source) :
    ∃ ts p f c s t, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
      Post p f c s t := by
  obtain ⟨ts,p,lex,read,f,c,s,t,run⟩ := h
  exact ⟨ts,p,f,c,s,t,lex,read,AsyncReject.effects run⟩

end JsProof.Test262.AsyncReject

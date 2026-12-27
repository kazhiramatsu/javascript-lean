import Test262AsyncConstructRead

/-!
Source-bound asynchronous constructor calls and dynamic early errors.
The successful execution entails the two parse goals, not just a match on
the names of the grammar restrictions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncConstruct
open GeneratorMeta (unpack)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passes p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : checked p = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,(check_iff _).mp ok⟩

variable {s t : World} {jobs : List (Async.Job Task)}

theorem syntax_paths {e : Example} (h : Execution (.early e) s jobs t) :
    ∃ f, compile e.accepted = some (.assignment f) ∧
      compile e.immediate = some (.syntaxError f) ∧
      compile e.rejected = some (.syntaxError f) ∧
      s.data.checks = [true] ∧ s.data.reports = [] ∧
      s.data.queue.delivered = [(0,.reject (.object 3))] ∧
      jobs.map Prod.fst = [.rejection,.report 2] ∧ t.data.reports = [Async.undef] := by
  obtain ⟨_,start⟩ := (AsyncEdge.sent h.start).1
  obtain ⟨f,test,ok,delivered,_,empty⟩ := throws_before_jobs start
  obtain ⟨accepted,now,later,_⟩ := same_error test
  exact ⟨f,accepted,now,later,ok,empty,delivered,history h,(finished h).2.2.1⟩

theorem executed {c : Call} (h : Execution (.invoke c) s jobs t) :
    ∃ code response, compile c.strings = some (.executable code) ∧
      firstStep code c.inputs = some response ∧
      ((response = .complete ∧ c.first = none ∧
        s.data.queue.delivered = [(0,AsyncGeneratorRequests.ended)]) ∨
      (∃ v test, response = .produce v ∧ c.first = some test ∧
        s.data.queue.pending = [0,4] ∧ s.data.queue.delivered = [])) := by
  obtain ⟨ops,start⟩ := (AsyncEdge.sent h.start).1
  change begin c = some (s.data,ops) at start
  obtain ⟨product,created,body⟩ := unpack start
  rw [call_or_construct] at created
  cases product with
  | executable code =>
    obtain ⟨first,step,ran⟩ := unpack body
    refine ⟨code,first,created,step,?_⟩
    cases first with
    | complete =>
      cases issued : c.first with
      | none =>
        rw [issued] at ran
        have eq := congrArg Prod.fst (Option.some.inj ran)
        exact .inl ⟨rfl,rfl,congrArg (fun a => a.queue.delivered) eq.symm⟩
      | some _ => rw [issued] at ran; cases ran
    | produce v =>
      cases issued : c.first with
      | some test =>
        rw [issued] at ran
        have eq := congrArg Prod.fst (Option.some.inj ran)
        exact .inr ⟨v,test,rfl,rfl,congrArg (fun a => a.queue.pending) eq.symm,
          congrArg (fun a => a.queue.delivered) eq.symm⟩
      | none => rw [issued] at ran; cases ran
  | _ => cases body

theorem Pass.observed {strict : Bool} {effective : String} (h : Pass strict effective) :
    ∃ ts p s jobs, ∃ t : World, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
      Execution p s jobs t ∧ view t.data = expected p ∧ jobs.map Prod.fst = (expected p).history ∧
      t.data.queue.delivered.map Prod.fst = t.data.queue.issued ∧ t.data.queue.pending = [] ∧
      t.data.reports = [Async.undef] ∧ t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧
      (∃ added, jobs = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added) ∧
      (∀ n, (driver p).run n = some t ↔ (expected p).history.length ≤ n) := by
  obtain ⟨ts,p,lex,read,s,jobs,t,run⟩ := h
  obtain ⟨order,pending,notice,idle,handled⟩ := finished run
  exact ⟨ts,p,s,jobs,t,lex,read,run,AsyncConstruct.observed run,history run,
    order,pending,notice,idle,handled,run.queue,budget run⟩

theorem Pass.replay {strict : Bool} {effective : String} (h : Pass strict effective) :
    ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ checked p = true := by
  obtain ⟨ts,p,lex,read,ok⟩ := h
  exact ⟨ts,p,lex,read,(check_iff _).mpr ok⟩

end JsProof.Test262.AsyncConstruct

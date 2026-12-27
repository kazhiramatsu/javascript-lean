import Test262AsyncPromiseOrderEffects

/-!
The timeline cuts the native event log at every reaction boundary. Entries are in execution order, even across absent handlers. Their sequence snapshots record the complete effects before and after the actual job.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseOrder
open PromiseMethod (pushes Job)
abbrev Log := List PromiseMethod.Event
abbrev Sequence := List Async.Value

inductive Journal (roster : List Listener) :
    Sequence → Log → List Entry → Sequence → Log → Prop
  | nil {v log} : Journal roster v log [] v log
  | next {v log e delta es last finish} : e.listener ∈ roster → e.before = v →
      e.after = v ++ pushes delta →
      Journal roster e.after (log ++ delta) es last finish →
      Journal roster v log (e::es) last finish

variable {roster : List Listener} {es : List Entry} {v last : Sequence} {log finish : Log}

theorem Journal.total (steps : Journal roster v log es last finish) :
    ∃ events, finish = log ++ events ∧ last = v ++ pushes events := by
  induction steps with
  | nil => exact ⟨[],(List.append_nil _).symm,(List.append_nil _).symm⟩
  | @next _ _ _ delta _ _ _ _ _ added _ ih =>
    obtain ⟨tail,events,value⟩ := ih
    refine ⟨delta ++ tail,?_,?_⟩
    · rw [events,List.append_assoc]
    · rw [value,added,List.append_assoc,PromiseMethod.pushes_append]

theorem Journal.located {e : Entry} (steps : Journal roster v log es last finish)
    (here : e ∈ es) : e.listener ∈ roster ∧
      ∃ pre during post, finish = log ++ pre ++ during ++ post ∧
        e.before = v ++ pushes pre ∧ e.after = e.before ++ pushes during ∧
        last = e.after ++ pushes post := by
  induction steps with
  | nil => cases here
  | @next _ _ _ delta _ _ _ known before after rest ih =>
    cases here with
    | head =>
      obtain ⟨post,events,result⟩ := rest.total
      refine ⟨known,[],delta,post,?_,?_,?_,result⟩
      · rw [List.append_nil]; exact events
      · rw [before]; exact (List.append_nil _).symm
      · rw [before]; exact after
    | tail _ later =>
      obtain ⟨known,pre,during,post,events,l,d,z⟩ := ih later
      refine ⟨known,delta ++ pre,during,post,?_,?_,d,z⟩
      · rw [events,List.append_assoc _ delta pre]
      · rw [l,after,List.append_assoc,PromiseMethod.pushes_append]

theorem history {s t : State} {jobs : List Job} (run : Reactions.Runs engine s jobs t) :
    t.listeners = s.listeners ∧ t.groups = s.groups ∧
    ∃ added, t.entries = s.entries ++ added ∧ jobs = added.map Entry.job ∧
      Journal s.listeners s.world.sequence s.world.trace added t.world.sequence t.world.trace := by
  induction run with
  | idle _ => exact ⟨rfl,rfl,[],(List.append_nil _).symm,rfl,.nil⟩
  | @next s t u j _ _ _ called _ ih =>
    obtain ⟨l,w,read,response,eq⟩ := (handle_iff (pop s) j t).mp called
    subst t
    obtain ⟨member,tag⟩ := decoded read
    obtain ⟨delta,tr,seq,_⟩ := (response_effect response).effects.events
    let e := record (pop s) l j.2 w
    have jobEq : e.job = j := by
      change (l.tag,j.2) = j
      rw [tag]
    obtain ⟨same,groups,es,added,jobs,steps⟩ := ih
    refine ⟨same,groups,e::es,?_,?_,.next (delta := delta) member rfl seq ?_⟩
    · change u.entries = (s.entries ++ [e]) ++ es at added
      rw [added,List.append_assoc]
      rfl
    · rw [List.map_cons,jobEq,jobs]
    · change w.trace = s.world.trace ++ delta at tr
      rw [← tr]
      exact steps

theorem File.Execution.journal {f : File} {t : State} (run : f.Execution t) :
    ∃ s, f.start = some s ∧ t.listeners = s.listeners ∧ t.groups = s.groups ∧
      Reactions.Runs engine s (t.entries.map Entry.job) t ∧
      Journal t.listeners s.world.sequence s.world.trace t.entries t.world.sequence t.world.trace := by
  obtain ⟨s,_,started,queue,_⟩ := run
  have init : s.entries = [] := (Setup.launch (s := {}) (stmts := f.statements) started).same
  obtain ⟨same,groups,more,events,jobs,steps⟩ := history queue
  rw [init,List.nil_append] at events
  refine ⟨s,started,same,groups,?_,?_⟩
  · rw [events,← jobs]; exact queue
  · rw [same,events]; exact steps

theorem File.Execution.cut {f : File} {t : State} {e : Entry} (run : f.Execution t)
    (seen : e ∈ t.entries) :
    e.listener ∈ t.listeners ∧
      ∃ pre during post, t.world.trace = pre ++ during ++ post ∧
        e.before = pushes pre ∧ e.after = e.before ++ pushes during ∧
        t.world.sequence = e.after ++ pushes post := by
  obtain ⟨s,start,_,_,_,steps⟩ := run.journal
  obtain ⟨registered,pre,during,post,log,before,after,result⟩ := steps.located seen
  obtain ⟨head,trace,seq,_⟩ :=
    (Setup.launch (s := {}) (stmts := f.statements) start).native.effects.events
  change s.world.trace = head at trace
  change s.world.sequence = pushes head at seq
  refine ⟨registered,s.world.trace ++ pre,during,post,log,?_,after,result⟩
  rw [before,seq,trace,PromiseMethod.pushes_append]

end JsProof.Test262.AsyncPromiseOrder

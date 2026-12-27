import Test262AsyncBindingCorrect

/-! Phase boundaries and a source-observable write. The final observer
    runs outside the parameter scope. For a body ending with a counter
    increment, recover its previous value, commit and actual final read. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncBinding
open Destructuring (State bind_normal_iff then_normal_iff sequence_iff)

variable {p : Program} {helpers : Bool} {ready d : State}

structure Setup (p : Program) (ready : State) : Prop where
  generator : p.call.site.generator = true
  stages : ∃ init holder receiver v arg invoked framed bound,
    Destructuring.Sequence Destructuring.initial (Destructuring.entryState p.call) p.call.setup init ∧
    (Destructuring.publishHolder p.call.site).run init = some (.ok (),holder) ∧
    (Destructuring.enter p.call.site).run holder = some (.ok (),receiver) ∧
    (Destructuring.expression "" p.call.argument).run receiver = some (.ok v,arg) ∧
    (Destructuring.invokeSite p.call.site).run arg = some (.ok (),invoked) ∧
    (Destructuring.scope p.call).run invoked = some (.ok (),framed) ∧
    (Destructuring.bindValue p.call.pattern v).run framed = some (.ok (),bound) ∧
    ready = bound.push .suspended

theorem required {a : Bool} {s t : State} (h : (Destructuring.require a).run s = some (.ok (),t)) :
    a = true ∧ t = s := by
  cases a with
  | false => cases h
  | true => cases h; exact ⟨rfl,rfl⟩

theorem setup (h : p.start = some (.ok (),ready)) : Setup p ready := by
  unfold Program.start create at h
  obtain ⟨s,ok,h⟩ := then_normal_iff.mp h
  obtain ⟨generator,rfl⟩ := required ok
  obtain ⟨init,start,h⟩ := then_normal_iff.mp h
  obtain ⟨holder,placed,h⟩ := then_normal_iff.mp h
  unfold params at h
  obtain ⟨receiver,entered,h⟩ := then_normal_iff.mp h
  obtain ⟨v,arg,value,h⟩ := bind_normal_iff.mp h
  obtain ⟨invoked,called,h⟩ := then_normal_iff.mp h
  obtain ⟨framed,locals,h⟩ := then_normal_iff.mp h
  obtain ⟨bound,bindings,h⟩ := then_normal_iff.mp h
  cases h
  exact ⟨generator,init,holder,receiver,v,arg,invoked,framed,bound,sequence_iff.mp start,
    placed,entered,value,called,locals,bindings,rfl⟩

theorem Execution.effects (h : Execution p helpers ready d) :
    Setup p ready ∧
    (reported d).data.heap = d.heap ∧
    (reported d).data.nextId = d.nextId ∧
    (reported d).data.globals = d.globals ∧
    (reported d).data.locals = [] ∧
    (reported d).data.history = .asserted :: d.history ∧
    (reported d).data.checks = d.checks+1 ∧
    Destructuring.global (reported d).data p.counter = some (.num p.expected) :=
  ⟨setup h.created,rfl,rfl,rfl,rfl,rfl,rfl,h.counter⟩

theorem last_test {tests : List Destructuring.Test} {op : Destructuring.Test}
    (h : Destructuring.Sequence (Destructuring.test helpers) ready (tests ++ [op]) d) :
    ∃ t, Destructuring.Sequence (Destructuring.test helpers) ready tests t ∧
      (Destructuring.test helpers op).run t = some (.ok (),d) := by
  induction tests generalizing ready with
  | nil =>
    cases h with
    | cons ok tail => cases tail; exact ⟨_,.done,ok⟩
  | cons test tail ih =>
    cases h with
    | cons ok rest =>
      obtain ⟨t,seq,last⟩ := ih rest
      exact ⟨t,.cons ok seq,last⟩

def CounterStep (x : String) (before after : State) (n : Nat) : Prop :=
  Destructuring.global before x = some (.num n) ∧
  n < 9007199254740991 ∧
  after = { before.push (.write x (.num (n+1))) with
    globals := (x,.num (n+1)) :: before.globals }

theorem committed {x : String}
    (h : (Destructuring.test helpers (.bump x)).run ready = some (.ok (),d)) :
    ∃ n, CounterStep x ready d n := by
  change (Destructuring.increment x >>= fun _ => pure ()).run ready = _ at h
  obtain ⟨v,t,inc,done⟩ := bind_normal_iff.mp h
  cases done
  unfold Destructuring.increment at inc
  obtain ⟨s,u,read,inc⟩ := bind_normal_iff.mp inc
  have pair : ((Except.ok ready : Except Destructuring.Error State), ready) = (.ok s,u) :=
    Option.some.inj read
  have eq := Except.ok.inj (congrArg Prod.fst pair)
  have eq' : ready = u := congrArg Prod.snd pair
  subst s u
  obtain ⟨_,w,ok,inc⟩ := bind_normal_iff.mp inc
  obtain ⟨_,eq⟩ := required ok
  subst w
  cases prev : Destructuring.global ready x with
  | none => rw [prev] at inc; cases inc
  | some old =>
    rw [prev] at inc
    cases old with
    | num n =>
      dsimp only at inc
      obtain ⟨_,next,guarded,written⟩ := bind_normal_iff.mp inc
      obtain ⟨valid,cont⟩ := required guarded
      subst next
      cases written
      exact ⟨n,prev,of_decide_eq_true valid,rfl⟩
    | _ => cases inc

theorem Execution.increment {tests : List Destructuring.Test}
    (h : Execution p helpers ready d) (last : p.call.body = tests ++ [.bump p.counter]) :
    ∃ t n, Destructuring.Sequence (Destructuring.test helpers) (ready.push .entered) tests t ∧
      CounterStep p.counter t d n ∧ p.expected = n+1 := by
  have body := h.body
  rw [last] at body
  obtain ⟨t,trace,written⟩ := last_test body
  obtain ⟨n,step⟩ := committed written
  refine ⟨t,n,trace,step,?_⟩
  have observed := h.counter
  rw [step.2.2] at observed
  have read : Destructuring.global
      { t.push (.write p.counter (.num (n+1))) with
        globals := (p.counter,.num (n+1)) :: t.globals } p.counter = some (.num (n+1)) :=
    Destructuring.lookup_here _ _ _
  rw [read] at observed
  exact (Destructuring.Value.num.inj (Option.some.inj observed)).symm

end JsProof.Test262.AsyncBinding

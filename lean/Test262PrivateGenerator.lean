import Test262PrivateGeneratorCall

/-!
The required includes are checked against parsed operations. Property
probes and private generator calls run in one shared class store. Each
call receives its own argument array and generator identity.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateGenerator
open Values Objects

def step (w : World) : Check → Option (Fields.Event × World)
  | .ordinary check => do
    let (event,next) ← Fields.step [] w.heap check
    return (event,{w with heap := next})
  | .delegated req => do
    let (result,next) ← req.invoke w
    let value := result.project req.projection
    if Harness.same value req.expected then some (.same (.primitive value),next)
    else none

inductive Passed (w : World) : Check → Fields.Event → World → Prop
  | ordinary : Fields.Passed [] w.heap check event after →
      Passed w (.ordinary check) event {w with heap := after}
  | delegated : Request.Executed req w result after →
      result.project req.projection = req.expected →
      Passed w (.delegated req) (.same (.primitive req.expected)) after

theorem passed {w check event after} (ok : step w check = some (event,after)) :
    Passed w check event after := by
  cases check with
  | ordinary c =>
    rw [step] at ok
    obtain ⟨⟨ev,next⟩,done,ok⟩ := Fields.splitBind ok
    cases ok
    exact .ordinary (Fields.passed done)
  | delegated req =>
    rw [step] at ok
    obtain ⟨⟨result,next⟩,done,ok⟩ := Fields.splitBind ok
    change (if Harness.same (result.project req.projection) req.expected then
      some (Fields.Event.same (.primitive (result.project req.projection)),next)
      else none) = some (event,after) at ok
    split at ok
    · rename_i valid
      have same := (Harness.same_iff _ _).mp valid
      rw [same] at ok
      cases ok
      exact .delegated (Request.executed done) same
    · cases ok

def execute (w : World) : List Check → Option (List Fields.Event × World)
  | [] => some ([],w)
  | c :: rest => do
    let (event,next) ← step w c
    let (tail,after) ← execute next rest
    return (event :: tail,after)

inductive Completes : World → List Check → List Fields.Event → World → Prop
  | done : Completes w [] [] w
  | next : Passed w c event after → Completes after rest tail final →
      Completes w (c :: rest) (event :: tail) final

theorem completed {w cs events final} (ok : execute w cs = some (events,final)) :
    Completes w cs events final := by
  induction cs generalizing w events with
  | nil => cases ok; exact .done
  | cons c rest ih =>
    rw [execute] at ok
    obtain ⟨⟨evt,next⟩,first,ok⟩ := Fields.splitBind ok
    obtain ⟨⟨tail,after⟩,more,ok⟩ := Fields.splitBind ok
    cases ok
    exact .next (passed first) (ih more)

theorem Completes.at_call {w pre req post events final}
    (run : Completes w (pre ++ .delegated req :: post) events final) :
    ∃ before first result after last, Completes w pre first before ∧
      req.Executed before result after ∧ result.project req.projection = req.expected ∧
      Completes after post last final ∧
      events = first ++ .same (.primitive req.expected) :: last := by
  induction pre generalizing w events with
  | nil =>
    cases run with
    | next check rest =>
      cases check with
      | delegated ran same => exact ⟨_,[],_,_,_,.done,ran,same,rest,rfl⟩
  | cons a pre ih =>
    rw [List.cons_append] at run
    cases run with
    | next start rest =>
      obtain ⟨before,first,result,after,last,left,ran,same,right,order⟩ := ih rest
      cases order
      exact ⟨_,_ :: first,_,_,_,.next start left,ran,same,right,rfl⟩

def Program.run (p : Program) : Option (List Fields.Event × World) := do
  let w ← p.subject.start
  execute w p.checks

def Program.check (p : Program) (helpers : Bool) : Bool :=
  p.helpers == helpers && p.run.isSome

def Program.success (p : Program) : Prop :=
  ∃ w events after, p.subject.Ready w ∧ Completes w p.checks events after

theorem Program.sound {p : Program} {helpers} (ok : p.check helpers = true) :
    p.helpers = helpers ∧ p.success := by
  rw [check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨events,after⟩,done⟩ := (Fields.is_some p.run).mp ok.2
  rw [run] at done
  obtain ⟨w,start,done⟩ := Fields.splitBind done
  exact ⟨ok.1,w,events,after,Subject.ready start,completed done⟩

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.checks.any Check.invoked = true ∧ p.helpers = helpers ∧ p.success

theorem pass (helpers : Bool) {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : p.check helpers = true) (strict : Bool) : Pass helpers strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,parsed,parsed_call parsed,Program.sound ok⟩
end JsProof.Test262.Classes.PrivateGenerator

import Test262DynamicUpdateAwait

/-!
Three complete source files. The first dynamic import publishes a closure and a live variable. Only a later call through the namespace starts the consumer, which reaches the same global object and invokes the closure with its own argument. The same live export must visibly change before the final assertion can pass.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicUpdate
open Values
open Modules (File)
open Objects.Assign (bind_some_iff)
open DynamicArgument (guard_ok host)
open DynamicAwaitLiteral (result)

structure Trial where
  caller : Program
  start : Provider
  next : Consumer
  first : First
  last : Last
  deriving Repr

def evaluate (root a b : File) : Option Trial := do
  let p ← dependency provider a
  let c ← dependency consumer b
  let q ← script false p root.source
  guard (decide (p.name = a.name ∧ c.name = b.name ∧ root.name ≠ b.name))
  guard ((host root.name a).valid a.name && (host a.name b).valid b.name)
  guard (decide (Modules.Parse.ascii q.path = some a.name ∧ Modules.Parse.ascii p.path = some b.name))
  let first ← beginProvider p
  guard (Harness.same p.initial q.before)
  let last ← consume first c
  guard (Harness.same c.argument q.after && Harness.same c.exported q.result)
  guard (decide (p.initial ≠ c.argument))
  return ⟨q,p,c,first,last⟩

def check : List File → Bool
  | [root,a,b] => (evaluate root a b).isSome
  | _ => false

structure Completed (strict : Bool) (root a b : File) (t : Trial) : Prop where
  source : Parsed strict t.start root.source t.caller
  providerRead : dependency provider a = some t.start
  consumerRead : dependency consumer b = some t.next
  names : t.start.name = a.name ∧ t.next.name = b.name ∧ root.name ≠ b.name
  hostNames : (host root.name a).valid a.name = true ∧ (host a.name b).valid b.name = true
  paths : Modules.Parse.ascii t.caller.path = some a.name ∧
    Modules.Parse.ascii t.start.path = some b.name
  accepted : Accepted t.caller t.start t.next t.first t.last
  first : Ready t.start t.first
  second : Applied t.start t.first t.next t.last
  executions : ∀ l r, ∃ out, run t.caller t.start t.next l r = some out ∧
    Sequence t.caller t.start t.next l r out

theorem completed {root a b t} (ok : evaluate root a b = some t) (strict : Bool) :
    Completed strict root a b t := by
  unfold evaluate at ok
  obtain ⟨p,startText,ok⟩ := bind_some_iff.mp ok
  obtain ⟨c,nextText,ok⟩ := bind_some_iff.mp ok
  obtain ⟨q,rootText,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,names,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,hosts,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,paths,ok⟩ := bind_some_iff.mp ok
  obtain ⟨s,first,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,old,ok⟩ := bind_some_iff.mp ok
  obtain ⟨u,second,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,new,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,changes,ok⟩ := bind_some_iff.mp ok
  cases ok
  have compared := guard_ok new
  have ready := guard_ok hosts
  rw [Bool.and_eq_true] at compared ready
  have accepted : Accepted q p c s u :=
    ⟨first,second,guard_ok old,compared.1,compared.2,of_decide_eq_true (guard_ok changes)⟩
  exact ⟨both rootText strict,startText,nextText,of_decide_eq_true (guard_ok names),ready,
    of_decide_eq_true (guard_ok paths),accepted,begun first,applied (begun first) second,
    accepted.completed⟩

def Pass (strict : Bool) (files : List File) :=
  ∃ root a b t, files = [root,a,b] ∧ Completed strict root a b t

theorem sound {files} (ok : check files = true) : ∀ strict, Pass strict files := by
  intro strict
  match files with
  | [] | [_] | [_,_] | _::_::_::_::_ => cases ok
  | [root,a,b] =>
    rw [check] at ok
    cases cert : evaluate root a b with
    | none => rw [cert] at ok; cases ok
    | some t => exact ⟨root,a,b,t,rfl,completed cert strict⟩

theorem Completed.live {strict root a b t} (h : Completed strict root a b t) :
    ModuleLive.member t.start.db t.first.locals t.start.field (.space t.start.name) =
      some (.value (.scalar t.caller.before)) ∧
    ModuleLive.member t.start.db t.last.first t.start.field (.space t.start.name) =
      some (.value (.scalar t.caller.after)) ∧
    t.caller.before ≠ t.caller.after ∧
    ModuleLive.member t.next.db t.last.second "default" (.space t.next.name) =
      some (.value (.scalar t.caller.result)) ∧
    ∀ loc, loc ≠ t.start.address → ModuleLive.slot loc t.last.first = ModuleLive.slot loc t.first.locals := by
  rw [← (Harness.same_iff _ _).mp h.accepted.old,← (Harness.same_iff _ _).mp h.accepted.current,
    ← (Harness.same_iff _ _).mp h.accepted.value]
  exact ⟨h.second.old,h.second.current,h.accepted.changed,h.second.result,
    fun _ ne => h.second.stable h.first ne⟩

theorem Sequence.handled {p c q l r out} (h : Sequence q p c l r out) :
    out.calls.requests = [⟨0,.literal q.path,q.path,[]⟩,⟨1,.literal p.path,p.path,[]⟩] ∧
    out.calls.tasks.lookup 0 = some (.settled (result 0)) ∧
    out.calls.tasks.lookup 1 = some (.settled (result 1)) ∧
    out.calls.tasks.unhandled = [] ∧ out.calls.tasks.queue = [] := by
  obtain ⟨b,_,one,req,_,_,_,two⟩ := h.deferred
  have count : b.tasks.fresh = 1 := one.count
  have last := two.answer
  rw [count] at last
  refine ⟨?_,(two.keep _ ?_).trans one.answer,last,two.quiet.clean,two.quiet.idle⟩
  · rw [two.request,req,count];rfl
  · rw [count]; exact Nat.zero_lt_succ _

end JsProof.Test262.DynamicUpdate

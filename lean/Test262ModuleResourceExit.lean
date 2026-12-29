import Test262ModuleResourceQueue

/-!
Discharge one lexical scope. The protocol distinguishes a primitive
result, a synchronously fulfilled promise (including the adapter),
and an async method paused on a nonempty sequence of primitive values.
With no other code running, the only outstanding jobs are the resumed
method or the continuation of DisposeResources.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.ModuleResource
open Objects Objects.Resources

open Values

namespace Queue

def Released (t : Ledger) (d : Datum) : Prop :=
  t.queue = [(.finish,completed d)] ∧ t.unhandled = [] ∧
  ∃ u, resume t .finish (completed d) = some u ∧ u.queue = [] ∧ u.unhandled = []

theorem released {t : Ledger} {d} (jobs : t.queue = [(.finish,completed d)]) (clean : t.unhandled = []) :
    Released t d := by
  refine ⟨jobs,clean,{t with queue := []},?_,rfl,clean⟩
  unfold resume
  rw [jobs]
  simp only [beq_self_eq_true,decide_true,Bool.and_self]
  rfl

theorem immediate (d : Datum) :
    ∃ t, paused {} d .finish = some t ∧ Released t d := by
  obtain ⟨t,ok,one,safe,_⟩ := pausing {} d .finish rfl rfl
  exact ⟨_,ok,released one safe⟩

inductive Completes : List Nat → Prop where
  | now : paused {} .undef .finish = some t → Released t .undef → Completes []
  | later : paused start (.number (.ofNat n)) .method = some a →
      a.subscribe 0 .finish = some q → Waiting q n →
      resume q .method (number n) = some v → Reactions v ns s → Rest s [.finish] →
      s.settle 0 (completed .undef) = some t →
      t.lookup 0 = some (.settled (completed .undef)) →
      Released t .undef → Completes (n::ns)

theorem delivered (ns : List Nat) : Completes ns := by
  cases ns with
  | nil =>
    obtain ⟨_,wait,end_⟩ := immediate .undef
    exact .now wait end_
  | cons n ns =>
    obtain ⟨_,_,a,b,w⟩ := first n
    obtain ⟨_,c,start_⟩ := advance w
    obtain ⟨_,d,quiet⟩ := run start_ ns
    obtain ⟨_,e,jobs,hit,safe⟩ := finish quiet
    exact .later a b w c d quiet e hit (released jobs safe)

theorem no_early_finish {q n} (w : Waiting q n) :
    resume q .finish (completed .undef) = none ∧ q.lookup 0 = some (.pending [.finish]) := by
  refine ⟨?_,w.2.1⟩
  unfold resume
  rw [w.2.2.1]
  rfl

theorem Reactions.quiet {q ns t} (r : Reactions q ns t) :
    Rest t [.finish] ∧ t.fresh = q.fresh + ns.length := by
  induction r with
  | nil done => exact ⟨done,rfl⟩
  | @cons q n u v ns t old pause waiting go _ ih =>
    obtain ⟨_,hit,_,_,size,_⟩ := pausing q (.number (.ofNat n)) .method old.2.2.1 old.2.2.2
    cases Option.some.inj (pause.symm.trans hit)
    have eq : v = {u with queue := []} := by
      unfold resume at go
      rw [waiting.2.2.1] at go
      simp only [beq_self_eq_true,decide_true,Bool.and_self] at go
      exact (Option.some.inj go).symm
    refine ⟨ih.1,?_⟩
    rw [ih.2,eq,List.length_cons]
    change u.fresh + ns.length = _
    rw [size,Nat.add_assoc,Nat.add_comm 1]

end Queue

def Selection (m : Mode) : Prop :=
  select ops m.kind (.object 0) (literal m.symbol) = some (.normal (some m.entry),literal m.symbol)

structure Exits (m : Mode) (waits : List Nat) (value : Datum) : Prop where
  captured : Selection m
  invoked : Dispatch m
  receiver : m.entry.invocation = some call
  sync : m.kind = .sync → waits = [] ∧ syncCall m.entry = some call
  wrapped : m = .adapted → value = .undef ∧
    reply true (.ok (.primitive value)) = .awaitValue (.ok .undef)
  pending : m.kind = .async → value = .undef → Queue.Completes waits
  primitive : m.kind = .async → waits = [] →
    ∃ t, Queue.paused {} value .finish = some t ∧ Queue.Released t value
  resumed : m.kind = .async →
    let (c,_) := continueWith 2 {todo := []} (.ok (.primitive value)) true (literal m.symbol)
    c.hasAwaited = true ∧ next c = .done (.ok .undef)

theorem exits (m : Mode) (ns : List Nat) (v : Datum)
    (method : m ≠ .direct → ns = [] ∧ v = .undef) : Exits m ns v := by
  refine ⟨registered m,dispatched m,by cases m <;> rfl,?_,?_,
    fun _ _ => Queue.delivered ns,fun _ _ => Queue.immediate v,fun _ => ⟨rfl,rfl⟩⟩
  · intro k
    cases m with
    | sync => exact ⟨(method (by decide)).1,rfl⟩
    | adapted | direct => cases k
  · intro eq
    subst m
    exact ⟨(method (by decide)).2,rfl⟩

end JsProof.Test262.ModuleResource

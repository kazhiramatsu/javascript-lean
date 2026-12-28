import Test262EvalSyntaxObserve

/-!
Every successfully checked syntax error uses a fresh exception identity. Multiple attempts in one Script retain the heap entries left by prior attempts. Both strict and ordinary callers are covered by the same early-error rules.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalSyntax
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take finish tight textToken numberToken)
open EvalResult (Site Engine Performs)
open JumpEval (realm allocateError)
open GeneratorMeta (World poisonCall)

def run (s : State) : List Task → Option (List Event × State)
  | [] => some ([],s)
  | p :: rest => do
    let (event,u) ← step s p
    let (events,t) ← run u rest
    pure (event :: events,t)

inductive Sequence (caller : Bool) : State → List Task → List Event → State → Prop
  | done : Sequence caller s [] [] s
  | more : Checked caller s p e u → Sequence caller u ps es t →
      Sequence caller s (p :: ps) (e :: es) t

variable {caller : Bool} {s t : State} {tasks : List Task} {events : List Event}

theorem run_iff (caller : Bool) :
    run s tasks = some (events,t) ↔ Sequence caller s tasks events t := by
  constructor
  · induction tasks generalizing s events with
    | nil => intro ok; cases ok; exact .done
    | cons p ps ih =>
      intro ok
      obtain ⟨⟨e,u⟩,step,ok⟩ := unpack ok
      obtain ⟨⟨es,v⟩,next,ok⟩ := unpack ok
      cases ok
      exact .more ((step_iff caller).mp step) (ih next)
  · intro ok
    induction ok with
    | done => rfl
    | more step _ ih => exact repack ((step_iff caller).mpr step) (repack ih rfl)

theorem Sequence.counted (ok : Sequence caller s tasks events t) :
    events.length = tasks.length := by
  induction ok with
  | done => rfl
  | more _ _ ih => rw [List.length_cons,List.length_cons,ih]

theorem Sequence.addresses (ok : Sequence caller s tasks events t)
    {i o} (previous : s.world.heap.node i = some o) :
    t.world.heap.node i = some o ∧ ∀ event ∈ events, event.error ≠ i := by
  induction ok with
  | done => exact ⟨previous,fun _ h => nomatch h⟩
  | @more a p event u ps es last hit _ ih =>
    have same : (p.site.before a).world = a.world := by cases p.site <;> rfl
    have present : (p.site.before a).world.heap.node i = some o := by rw [same,previous]
    obtain ⟨kept,rest⟩ := ih (hit.preserved.2.2.2.2 i o present)
    refine ⟨kept,?_⟩
    intro e member
    cases member with
    | head =>
      intro eq
      have fresh := hit.fresh
      rw [eq,present] at fresh
      cases fresh
    | tail _ h => exact rest _ h

theorem Sequence.distinct (ok : Sequence caller s tasks events t) :
    events.Pairwise (fun e f => e.error ≠ f.error) := by
  induction ok with
  | done => exact .nil
  | more step remaining ih =>
    have freshIds := (remaining.addresses step.preserved.2.2.1).2
    exact .cons (fun e mem eq => freshIds e mem eq.symm) ih

theorem Sequence.checked (ok : Sequence caller s tasks events t) {e} (found : e ∈ events) :
    ∃ p before after, p ∈ tasks ∧ Checked caller before p e after := by
  induction ok with
  | done => cases found
  | more hit _ ih =>
    cases found with
    | head => exact ⟨_,_,_,.head _,hit⟩
    | tail _ m =>
      obtain ⟨p,a,b,mem,valid⟩ := ih m
      exact ⟨p,a,b,List.Mem.tail _ mem,valid⟩

def check (p : Program) : Bool :=
  !p.tasks.isEmpty && (run p.start p.tasks).isSome

def Observed (caller : Bool) (p : Program) :=
  ∃ events t, Sequence caller p.start p.tasks events t ∧ events.length = p.tasks.length ∧
    0 < events.length ∧ events.Pairwise (fun e f => e.error ≠ f.error)

theorem check_iff (caller : Bool) (p : Program) : check p = true ↔ Observed caller p := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨more,ok⟩
    cases h : run p.start p.tasks with
    | none => rw [h] at ok; cases ok
    | some pair =>
      obtain ⟨es,t⟩ := pair
      have seq := (run_iff caller).mp h
      refine ⟨es,t,seq,seq.counted,?_,seq.distinct⟩
      rw [seq.counted]
      cases eq : p.tasks with
      | nil => rw [eq] at more; cases more
      | cons => exact Nat.zero_lt_succ _
  · rintro ⟨es,t,seq,count,positive,_⟩
    rw [(run_iff caller).mpr seq]
    refine ⟨?_,rfl⟩
    rw [count] at positive
    cases eq : p.tasks with
    | nil => rw [eq] at positive; cases positive
    | cons => rfl

end JsProof.Test262.EvalSyntax

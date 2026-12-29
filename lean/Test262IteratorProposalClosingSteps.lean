import Test262IteratorProposalClosingRun

/-! Recover complete traces. After completion every next and return
leaves the underlying method history unchanged, for all hook bodies. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalClosing
open Objects
open IteratorTrace (Memory Registers Response Cell data)
open IteratorProposalSteps (accepts history)
open IteratorPlan (static_get)
open Iteration.Proposal.Group (Machine Resumed resumed)
open Iteration.Helper (Request)
open GeneratorMeta (guarded)

def Observed : Expected → Response → Prop
  | .ignored,r => accepts .ignored r = true
  | .throws e,r => accepts (.throws e) r = true
  | .result done,(.normal (.object i),h) =>
    ∀ ops : Calls Cell,
      Get ops h i IteratorResult.doneKey (.object i) h.nodes.length (.normal (.primitive (.flag done)),h) ∧
      Get ops h i IteratorResult.valueKey (.object i) h.nodes.length (.normal .undef,h)
  | .result _,_ => False

theorem observed {want r} (ok : observe want r = true) : Observed want r := by
  cases want with
  | ignored | throws => exact ok
  | result done =>
    obtain ⟨status,h⟩ := r
    cases status with
    | normal v =>
      cases v with
      | object =>
        obtain ⟨one,two⟩ := of_decide_eq_true ok
        exact fun ops => ⟨static_get one ops,static_get two ops⟩
      | _ => cases ok
    | _ => cases ok

theorem no_forward {m : Machine Registers} {h : Memory} {op saved cursor response}
    (finished : h.extra.phase = .completed)
    (ran : Resumed m h saved op (cursor,response)) :
    cursor = none ∧ history response.2 = history h ∧ response.2.extra.phase = .completed := by
  have unique := Iteration.Proposal.Group.deterministic ran
    (Iteration.Proposal.Group.after_completion finished op)
  cases unique
  exact ⟨rfl,rfl,finished⟩

def Called (b : Body) (f : Frame) (h : Memory) (op : Request) (want : Expected)
    (g : Frame) (t : Memory) :=
  readAt h (property op) f.helper (fn op) ∧
  ∃ cursor status, Resumed (machine b f.source f.record) h f.saved op (cursor,status,t) ∧
    (data t).invalid = false ∧ Observed want (status,t) ∧ g = {f with saved := cursor}

theorem called {b f h op want g t} (ok : call b f h op want = some (g,t)) :
    Called b f h op want g t := by
  unfold call at ok
  obtain ⟨_,got,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨cursor,status,u⟩,step,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,valid,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,claim,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  exact ⟨static_get (of_decide_eq_true (guarded got)),cursor,status,resumed step,
    of_decide_eq_true (guarded valid),observed (guarded claim),rfl⟩

inductive Single (b : Body) (cls : ObjectId) (f : Frame) (h : Memory) :
    Command → Frame → Memory → Prop where
  | call : Called b f h op want g t → Single b cls f h (.call op want) g t
  | count : counter h c = n → Single b cls f h (.count c n) f h
  | assign : Began b cls h a g t → Single b cls f h (.assign a) g t

theorem stepped {b cls f h c g t} (ok : single b cls f h c = some (g,t)) :
    Single b cls f h c g t := by
  cases c with
  | call => exact .call (called ok)
  | count =>
    obtain ⟨_,read,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .count (of_decide_eq_true (guarded read))
  | assign => exact .assign (began ok)

inductive Runs (b : Body) (cls : ObjectId) : Frame → Memory → List Command → Memory → Prop where
  | nil : Runs b cls f h [] h
  | cons : Single b cls f h c g t → Runs b cls g t cs u → Runs b cls f h (c::cs) u

theorem ran {b cls f h cs u} (ok : run b cls f h cs = some u) : Runs b cls f h cs u := by
  induction cs generalizing f h with
  | nil => cases ok; exact .nil
  | cons _ _ ih =>
    obtain ⟨⟨g,t⟩,one,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped one) (ih rest)

def Verified (p : Program) :=
  ∃ cls h f t u, Defined p.body cls h ∧ Began p.body cls h p.start f t ∧
    Runs p.body cls f t p.commands u

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases out : execute p with
  | none => rw [out] at ok; cases ok
  | some u =>
    unfold execute at out
    obtain ⟨⟨cls,h⟩,made,out⟩ := Assign.bind_some_iff.mp out
    obtain ⟨⟨f,t⟩,opened,out⟩ := Assign.bind_some_iff.mp out
    exact ⟨cls,h,f,t,u,defined made,began opened,ran out⟩

end JsProof.Test262.IteratorProposalClosing

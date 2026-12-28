import ObjectArrayFromRun

/-!
Operational derivations have no fuel parameter. Each iterator
observation uses the spread protocol, including skipped value access
on done, and closing uses the original pending completion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace ArrayFrom
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason)
variable {S : Type}

open Assignment.Closing (Closed close_iff)

def Invoked (ops : Ops S) (h : Heap S) : {α : Type} → Operation α → Outcome S α → Prop
  | _,.get i k,z => Get ops.hooks.call h i k (.object i) h.nodes.length z
  | _,.call fn self args,z => call ops h self args fn = z
  | _,.capture i,z => Captured ops.hooks h i z
  | _,.length i,z => ops.length h i = some z
  | _,.construct c size,z => ops.construct h c size = some z
  | _,.define i n v,z => ops.define h i n v = some z
  | _,.finish i n,z => ops.finish h i n = some z

def Performed (ops : Ops S) (h t : Heap S) (q : Frame) : Action → Prop
  | .blocked => False
  | .jump p => q = p ∧ t = h
  | .perform op ok bad => ∃ status, Invoked ops h op (status,t) ∧ q = resume ok bad status
  | .pull r go => ∃ move, Moved ops.hooks true r h (move,t) ∧ q = go move
  | .close it site err =>
    ∃ exit, Closed ops.hooks h it err.completion (exit,t) ∧ q = .stop site exit

def Step (ctx : Context) (ops : Ops S) (h : Heap S) (p : Frame) (t : Heap S) (q : Frame) :=
  Performed ops h t q (action ctx ops h p)

inductive Runs (ctx : Context) (ops : Ops S) : Heap S → Frame → End S → Prop where
  | stop : Runs ctx ops h (.stop site status) ⟨site,status,h⟩
  | next : Step ctx ops h p t q → Runs ctx ops t q out → Runs ctx ops h p out

variable {ops : Ops S} {ctx : Context} {h t : Heap S} {p q : Frame} {out : End S} {n : Nat}

theorem invoke_iff {α : Type} {op : Operation α} {answer : Outcome S α} :
    invoke ops h op = some answer ↔ Invoked ops h op answer := by
  cases op with
  | get => exact get_iff.symm
  | call => exact ⟨Option.some.inj,congrArg some⟩
  | capture => exact direct_iff
  | length | construct | define | finish => exact Iff.rfl

theorem perform_iff {a : Action} : perform ops h a = some (q,t) ↔ Performed ops h t q a := by
  cases a with
  | blocked => exact ⟨(fun bad => by cases bad),False.elim⟩
  | jump =>
    constructor
    · intro ok;cases ok;exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩;rfl
  | perform =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,did,eq⟩ := Assign.bind_some_iff.mp ok
      cases eq;exact ⟨_,invoke_iff.mp did,rfl⟩
    · rintro ⟨_,did,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨_,invoke_iff.mpr did,rfl⟩
  | pull =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,did,eq⟩ := Assign.bind_some_iff.mp ok
      cases eq;exact ⟨_,step_iff.mp did,rfl⟩
    · rintro ⟨_,did,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨_,step_iff.mpr did,rfl⟩
  | close =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,did,eq⟩ := Assign.bind_some_iff.mp ok
      cases eq;exact ⟨_,close_iff.mp did,rfl⟩
    · rintro ⟨_,did,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨_,close_iff.mpr did,rfl⟩

theorem tick_iff : tick ctx ops h p = some (q,t) ↔ Step ctx ops h p t q := perform_iff

theorem sound (ok : run ctx ops n h p = some out) : Runs ctx ops h p out := by
  induction n generalizing h p with
  | zero => cases ok
  | succ _ ih =>
    rw [run] at ok
    cases done : stopped p with
    | some status => cases p <;> cases done;cases ok;exact .stop
    | none =>
      rw [done] at ok
      obtain ⟨⟨_,_⟩,one,rest⟩ := Assign.bind_some_iff.mp ok
      exact .next (tick_iff.mp one) (ih rest)

theorem Runs.complete (steps : Runs ctx ops h p out) :
    ∃ min, ∀ n, min ≤ n → run ctx ops n h p = some out := by
  induction steps with
  | stop =>
    refine ⟨1,?_⟩
    intro n bound
    cases n with
    | zero => cases bound
    | succ => rfl
  | @next h p t q out one _ ih =>
    obtain ⟨min,done⟩ := ih
    refine ⟨min+1,?_⟩
    intro n bound
    cases n with
    | zero => cases bound
    | succ n =>
      have live : stopped p = none := by cases p <;> first | rfl | cases one
      rw [run,live]
      exact Assign.bind_some_iff.mpr ⟨_,tick_iff.mpr one,done n (Nat.le_of_succ_le_succ bound)⟩

theorem Runs.unique {other : End S} (a : Runs ctx ops h p out) (b : Runs ctx ops h p other) :
    out = other := by
  obtain ⟨n,left⟩ := a.complete
  obtain ⟨m,right⟩ := b.complete
  exact Option.some.inj ((left (n+m) (Nat.le_add_right _ _)).symm.trans
    (right (n+m) (Nat.le_add_left _ _)))

end ArrayFrom

end JsProof.Objects.Iteration

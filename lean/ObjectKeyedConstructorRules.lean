import ObjectKeyedConstructor

/-!
Every tick accounts for a real Get, Call, IteratorClose or control
transition. Runs have no fuel bound. Any proven execution reaches the
same end under every sufficient budget.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

namespace Constructor
open Assignment.Closing (Hooks Closed close_iff)

variable {S : Type} {ops : Hooks S} {ctx : Context} {h t : Heap S} {p q : Frame}
  {out : End S} {n : Nat}

def Performed (ops : Hooks S) (h t : Heap S) (q : Frame) : Action → Prop
  | .terminal => False
  | .jump other => q = other ∧ t = h
  | .read i k ok bad =>
    ∃ result, Get ops.call h i k (.object i) h.nodes.length (result,t) ∧
      q = dispatch ok bad result
  | .invoke fn self args ok bad =>
    ∃ result, call ops h self args fn = (result,t) ∧ q = dispatch ok bad result
  | .close it origin prior =>
    ∃ result, Closed ops h it prior.completion (result,t) ∧ q = .stop origin result

def Step (ctx : Context) (ops : Hooks S) (h : Heap S) (p : Frame) (t : Heap S) (q : Frame) :=
  Performed ops h t q (action ctx ops h p)

inductive Runs (ctx : Context) (ops : Hooks S) : Heap S → Frame → End S → Prop
  | done {h : Heap S} : Runs ctx ops h (.stop stage result) ⟨stage,result,h⟩
  | more {h : Heap S} {p : Frame} {t : Heap S} {q : Frame} : Step ctx ops h p t q → Runs ctx ops t q result → Runs ctx ops h p result

theorem perform_iff {a : Action} :
    perform ops h a = some (q,t) ↔ Performed ops h t q a := by
  cases a with
  | terminal => exact ⟨fun bad => (by cases bad),False.elim⟩
  | jump _ =>
    constructor
    · intro ok;cases ok;exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩;rfl
  | read =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,got,done⟩ := Assign.bind_some_iff.mp ok
      cases done;exact ⟨_,get_iff.mpr got,rfl⟩
    · rintro ⟨_,got,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨_,get_iff.mp got,rfl⟩
  | invoke fn self args =>
    constructor
    · intro ok
      cases got : call ops h self args fn with
      | mk result state =>
        rw [perform,got] at ok
        cases ok;exact ⟨_,got,rfl⟩
    · rintro ⟨_,got,rfl⟩
      rw [perform,got]
  | close =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,did,done⟩ := Assign.bind_some_iff.mp ok
      cases done;exact ⟨_,close_iff.mp did,rfl⟩
    · rintro ⟨_,did,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨_,close_iff.mpr did,rfl⟩

theorem tick_iff : tick ctx ops h p = some (q,t) ↔ Step ctx ops h p t q := perform_iff

theorem run_sound (ok : run ctx ops n h p = some out) : Runs ctx ops h p out := by
  induction n generalizing h p with
  | zero => cases ok
  | succ _ ih =>
    rw [run] at ok
    cases hit : stopped p with
    | some _ => cases p <;> cases hit;cases ok;exact .done
    | none =>
      rw [hit] at ok
      obtain ⟨⟨_,_⟩,one,rest⟩ := Assign.bind_some_iff.mp ok
      exact .more (tick_iff.mp one) (ih rest)

theorem Runs.complete (ok : Runs ctx ops h p out) :
    ∃ bound, ∀ n, bound ≤ n → run ctx ops n h p = some out := by
  induction ok with
  | done =>
    refine ⟨1,?_⟩
    intro n le
    cases n with
    | zero => cases le
    | succ _ => rfl
  | @more out h p t q one _ ih =>
    obtain ⟨bound,replay⟩ := ih
    refine ⟨bound+1,?_⟩
    intro n le
    cases n with
    | zero => cases le
    | succ n =>
      have hit : stopped p = none := by cases p <;> first | rfl | cases one
      rw [run,hit]
      exact Assign.bind_some_iff.mpr ⟨_,tick_iff.mpr one,replay n (Nat.le_of_succ_le_succ le)⟩

theorem Runs.unique {other : End S} (a : Runs ctx ops h p out) (b : Runs ctx ops h p other) :
    out = other := by
  obtain ⟨n,one⟩ := a.complete
  obtain ⟨m,two⟩ := b.complete
  exact Option.some.inj ((one (n+m) (Nat.le_add_right _ _)).symm.trans
    (two (n+m) (Nat.le_add_left _ _)))

end Constructor

end JsProof.Objects.Keyed

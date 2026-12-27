import ObjectKeyedCombine

/-!
Each executable tick is exactly one transition. The induction over Runs
makes fuel a search aid. Every normal derivation admits a finite bound
and can be replayed with any greater bound.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

namespace Combine
variable {S : Type} {o : Hooks S} {op : Op} {s t z : S} {p q : Point}
  {answer : Answer} {n : Nat}

private theorem takePair {A B : Type} {x : Option A} {f : A → Option B} {v : B} :
    (x >>= f) = some v ↔ ∃ a, x = some a ∧ f a = some v := by
  constructor
  · intro ok
    cases x with
    | none => cases ok
    | some _ => exact ⟨_,rfl,ok⟩
  · rintro ⟨_,rfl,ok⟩;exact ok

theorem tick_iff : tick o op s p = some (q,t) ↔ Step o op s t q p := by
  cases p with
  | done _ => exact ⟨fun bad => (by cases bad),False.elim⟩
  | start m =>
    rw [tick,Step]
    cases choose op (size (o.data s)) m with
    | asks | reject =>
      constructor
      · intro ok;cases ok;exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩;rfl
    | iterates =>
      constructor
      · intro ok
        obtain ⟨_,opened,done⟩ := takePair.mp ok
        cases done;exact ⟨opened,rfl⟩
      · rintro ⟨opened,rfl⟩;exact takePair.mpr ⟨_,opened,rfl⟩
  | ask i acc =>
    rw [tick,Step]
    constructor
    · cases hit : advance (scanTable op (o.data s) acc) (.openAt i) with
      | done =>
        intro ok;cases ok
        exact .inl ⟨advance_iff.mp hit,rfl,rfl⟩
      | yield e j =>
        intro ok
        obtain ⟨⟨_,_⟩,called,done⟩ := takePair.mp ok
        cases done
        exact .inr ⟨e,j,_,advance_iff.mp hit,called,rfl⟩
    · rintro (⟨stop,rfl,rfl⟩|⟨_,_,_,next,called,rfl⟩)
      · rw [advance_iff.mpr stop]
      · rw [advance_iff.mpr next]
        exact takePair.mpr ⟨_,called,rfl⟩
  | pull acc =>
    rw [tick,Step]
    constructor
    · intro ok
      obtain ⟨⟨next,u⟩,got,rest⟩ := takePair.mp ok
      cases next with
      | none => cases rest;exact .inl ⟨got,rfl⟩
      | some k =>
        cases stop : breaks op k (o.data u) with
        | false =>
          dsimp only at rest
          rw [stop] at rest
          cases rest
          exact .inr (.inl ⟨k,got,stop,rfl⟩)
        | true =>
          dsimp only at rest
          rw [stop] at rest
          obtain ⟨_,closed,done⟩ := takePair.mp rest
          cases done
          exact .inr (.inr ⟨k,u,got,stop,closed,rfl⟩)
    · rintro (⟨got,rfl⟩|⟨_,got,stop,rfl⟩|⟨_,_,got,stop,closed,rfl⟩)
      · exact takePair.mpr ⟨_,got,rfl⟩
      · refine takePair.mpr ⟨_,got,?_⟩
        dsimp only
        rw [stop];rfl
      · refine takePair.mpr ⟨_,got,?_⟩
        dsimp only
        rw [stop]
        exact takePair.mpr ⟨_,closed,rfl⟩

theorem run_sound (ok : run o op n s p = some (answer,z)) : Runs o op s p answer z := by
  induction n generalizing s p with
  | zero => cases ok
  | succ _ ih =>
    cases p with
    | done _ => cases ok;exact .endOf
    | _ =>
      obtain ⟨⟨_,_⟩,first,rest⟩ := takePair.mp ok
      exact .more (tick_iff.mp first) (ih rest)

theorem Runs.complete (proof : Runs o op s p answer z) :
    ∃ bound, ∀ n, bound ≤ n → run o op n s p = some (answer,z) := by
  induction proof with
  | endOf =>
    refine ⟨1,?_⟩
    intro n le
    cases n with
    | zero => cases le
    | succ _ => rfl
  | @more s t q p answer z first _ rest =>
    obtain ⟨bound,ih⟩ := rest
    refine ⟨bound+1,?_⟩
    intro n le
    cases n with
    | zero => cases le
    | succ n =>
      cases p with
      | done _ => cases first
      | _ => exact takePair.mpr ⟨_,tick_iff.mpr first,ih n (Nat.le_of_succ_le_succ le)⟩

theorem Runs.unique {a : Answer} (x : Runs o op s p answer z) (y : Runs o op s p a t) :
    answer = a ∧ z = t := by
  obtain ⟨n,one⟩ := x.complete
  obtain ⟨m,two⟩ := y.complete
  have eq := (one (n+m) (Nat.le_add_right _ _)).symm.trans (two (n+m) (Nat.le_add_left _ _))
  cases eq;exact ⟨rfl,rfl⟩

end Combine

end JsProof.Objects.Keyed

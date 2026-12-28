import Test262ClassicForProgress

/-!
WhileLoopEvaluation and DoWhileLoopEvaluation share the suffix starting with a guard. The cost counts guard evaluations. A do body that exits immediately needs no guard. Fuel exhaustion is the outer Option.none.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhileLoop
open ClassicFor (Action Final Loop Next Trace skip)
open ForOf (Exit Scalar)
open JsProof.Objects.Properties (truthy)

inductive Order where
  | pre | post
  deriving Lean.ToExpr, DecidableEq

structure Code (S : Type) where
  test : Action S Objects.Value
  body : S → Exit × S

variable {S : Type} {m : Code S} {labels : List String} {s : S}
  {order : Order} {p : Next S} {r : Final S} {n fuel : Nat}

def Code.machine (m : Code S) : Loop S := ⟨skip,skip,m.test,m.body,skip⟩

def enter (order : Order) (m : Code S) (labels : List String) (s : S) :=
  match order with
  | .pre => Next.more .undef s
  | .post =>
    let (e,t) := m.body s
    m.machine.after labels .undef e t

inductive Begin (m : Code S) (labels : List String) (s : S) : Order → Next S → Prop
  | before : Begin m labels s .pre (.more .undef s)
  | stop : m.body s = (e,t) → e.continues labels = false →
      Begin m labels s .post (.done ⟨.body,e.fill (some .undef),t⟩)
  | guards : m.body s = (e,t) → e.continues labels = true →
      Begin m labels s .post (.more (e.carried .undef) t)

theorem begin_iff : enter order m labels s = p ↔ Begin m labels s order p := by
  constructor
  · intro h
    subst p
    cases order with
    | pre => exact .before
    | post =>
      rw [enter]
      cases work : m.body s with
      | mk e t =>
        dsimp only
        cases go : e.continues labels with
        | false => rw [Loop.after,go];exact .stop work go
        | true => rw [Loop.after,go];exact .guards work go
  · intro h
    cases h with
    | before => rfl
    | stop eq no => rw [enter,eq];dsimp only;rw [Loop.after,no];rfl
    | guards eq yes => rw [enter,eq];dsimp only;rw [Loop.after,yes];rfl

def Execution (order : Order) (m : Code S) (labels : List String)
    (tests : Nat) (s : S) (r : Final S) : Prop :=
  ∃ p, Begin m labels s order p ∧ Trace m.machine labels tests p r

def run (order : Order) (m : Code S) (labels : List String) (fuel : Nat) (s : S) :=
  ClassicFor.execute m.machine labels fuel (enter order m labels s)

theorem equivalent :
    Execution order m labels n s r ↔ Trace m.machine labels n (enter order m labels s) r := by
  constructor
  · rintro ⟨_,begin,tr⟩
    rw [begin_iff.mpr begin]
    exact tr
  · exact fun tr => ⟨_,begin_iff.mp rfl,tr⟩

theorem run_iff :
    run order m labels fuel s = some r ↔ ∃ n, n ≤ fuel ∧ Execution order m labels n s r := by
  rw [run,ClassicFor.execute_iff]
  constructor
  · rintro ⟨n,le,tr⟩;exact ⟨n,le,equivalent.mpr tr⟩
  · rintro ⟨n,le,h⟩;exact ⟨n,le,equivalent.mp h⟩

theorem Execution.exact (h : Execution order m labels n s r) (budget : Nat) :
    (run order m labels budget s = some r ↔ n ≤ budget) ∧
    (run order m labels budget s = none ↔ budget < n) := by
  have tr := equivalent.mp h
  unfold run
  rcases Nat.lt_or_ge budget n with small | le
  · rw [tr.insufficient small]
    exact ⟨⟨fun no => (nomatch no),fun bad => absurd bad (Nat.not_le.mpr small)⟩,
      ⟨fun _ => small,fun _ => rfl⟩⟩
  · rw [tr.replay le]
    exact ⟨⟨fun _ => le,fun _ => rfl⟩,
      ⟨fun no => (nomatch no),fun bad => absurd bad (Nat.not_lt.mpr le)⟩⟩

theorem Execution.deterministic {q : Final S} {k}
    (left : Execution order m labels n s r) (right : Execution order m labels k s q) :
    n = k ∧ r = q := by
  have a := (left.exact n).1.mpr (Nat.le_refl _)
  have b := (right.exact k).1.mpr (Nat.le_refl _)
  have first := Nat.not_lt.mp (show ¬k < n from fun bad => by
    have impossible := (left.exact k).2.mpr bad
    rw [b] at impossible
    cases impossible)
  have same := Option.some.inj (((left.exact k).1.mpr first).symm.trans b)
  cases same
  exact ⟨Nat.le_antisymm first ((right.exact n).1.mp a),rfl⟩

end JsProof.Test262.WhileLoop

import Test262EnumerateOwnFlagSetup

/-!
For a still heap the intrinsic own check is a pure function of the key.
The flag is set exactly when one iteration satisfies both conditions.
The negative assertion variant checks every selected own name.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.EnumerateOwnFlag
open Values Objects ForIn
open ForInGuard (count)

inductive Body where
  | avoid
  | mark (checkOwn : Text) (expected : Bool)
  deriving Repr, Lean.ToExpr

structure Program where
  init : Definition
  query : Text
  body : Body
  deriving Repr, Lean.ToExpr

def assertions (o : Object) (keys : List Text) (p : Program) : Bool :=
  let n := count o p.query keys
  match p.body with
  | .avoid => decide (n = 0)
  | .mark name expected =>
    Query.owns.test o name && decide (decide (n = 1) = expected)

def observe (p : Program) : Option Bool := do
  let (.normal (.object 1),h) ← define p.init | none
  let o ← dispatch h 1 .owns
  let (keys,_) ← run still 12 h (start 1)
  return assertions o keys p

def check (p : Program) : Bool := decide (observe p = some true)

def Passed (o : Object) (ks : List Text) (p : Program) : Prop :=
  match p.body with
  | .avoid => ∀ key ∈ ks, Query.owns.test o key = true → key ≠ p.query
  | .mark name expected => Query.owns.test o name = true ∧
      (expected = true ↔ p.query ∈ ks ∧ Query.owns.test o p.query = true)

def Verified (p : Program) : Prop :=
  ∃ h o ks, Installed p.init h ∧ CallsQuery h 1 .owns o ∧
    Walk still h (start 1) ks h ∧ ks.Nodup ∧
    (∀ k, k ∈ ks ↔ Visible h (some 1) k) ∧ Passed o ks p

theorem folded {h : Heap Unit} {ks o p}
    (walk : Walk still h (start 1) ks h) (ok : assertions o ks p = true) :
    Passed o ks p := by
  have criterion : count o p.query ks = 1 ↔
      p.query ∈ ks ∧ Query.owns.test o p.query = true := by
    rw [(walk.exact 1).2.2 p.query]
    exact (ForInGuard.tally o walk p.query).2
  unfold assertions at ok
  unfold Passed
  cases kind : p.body with
  | avoid =>
    rw [kind] at ok
    have never : count o p.query ks = 0 := of_decide_eq_true ok
    intro k member own same
    subst k
    have hit := criterion.mpr ⟨member,own⟩
    rw [hit] at never
    cases never
  | mark name expected =>
    rw [kind] at ok
    obtain ⟨own,flag⟩ := Bool.and_eq_true_iff.mp ok
    have value : decide (count o p.query ks = 1) = expected := of_decide_eq_true flag
    rw [← value]
    exact ⟨own,⟨fun b => criterion.mp (of_decide_eq_true b),
      fun hit => decide_eq_true (criterion.mpr hit)⟩⟩

theorem verified {p} (ok : check p = true) : Verified p := by
  have result : observe p = some true := of_decide_eq_true ok
  unfold observe at result
  obtain ⟨⟨v,h⟩,defined,rest⟩ := unpack result
  cases v with
  | normal v =>
    cases v with
    | object id =>
      match id with
      | 1 =>
        obtain ⟨o,method,rest⟩ := unpack rest
        obtain ⟨⟨ks,t⟩,ran,ok⟩ := unpack rest
        have walk := sound ran
        cases walk.unchanged
        exact ⟨h,o,ks,installed defined,dispatched method,walk,walk.once,
          (walk.exact 1).2.2,folded walk (Option.some.inj ok)⟩
      | 0 | _+2 => cases rest
    | _ => cases rest
  | _ => cases rest

end JsProof.Test262.EnumerateOwnFlag

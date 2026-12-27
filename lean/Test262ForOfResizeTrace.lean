import Test262ForOfResizeTransfer

/-!
Refine the for-of prefix to an ordered trace of physical reads,
observable Number results and at most one successful resize.
For the read-only profile the final block is literally the original.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Resize
open JsProof.Objects.DataViews (Bytes)
open JsProof.Objects.TypedArrays (Element Fixed SetRead Witness View)
open JsProof.Objects.Resizable (Block)
open TypedArrayResize (format)

inductive Visits (p : Scenario) (e : Element) (little : Bool) :
    Nat → State → Block → State → Block → Prop
  | empty : Visits p e little 0 s b s b
  | step : s.bound p e = some len → s.index < len →
      (p.offset+s.index+1)*e.bytes ≤ b.size →
      load e little (p.offset+s.index) b = .primitive (scalar e (s.current p)) →
      observed (load e little (p.offset+s.index) b) = some (.ofNat (s.current p)) →
      Effect p e s b next →
      Visits p e little n (s.next p e (s.current p)) next t k →
      Visits p e little (n+1) s b t k

variable {p : Scenario} {e : Element} {s t : State} {n : Nat} {v w : Scalar}
  {b k : Block} {little : Bool}

theorem Visits.count (steps : Visits p e little n s b t k) :
    t.index = s.index + n ∧ t.values.length = s.values.length + n := by
  induction steps with
  | empty => exact ⟨rfl,rfl⟩
  | step _ _ _ _ _ _ _ ih =>
    constructor
    · rw [ih.1,State.next]
      dsimp only
      rw [Nat.add_assoc,Nat.add_comm 1]
    · rw [ih.2,State.next]
      dsimp only
      rw [List.length_append,List.length_singleton,Nat.add_assoc,Nat.add_comm 1]

theorem Visits.shared (steps : Visits p e little n s b t k)
    (plain : p.request = none) : k = b := by
  induction steps with
  | empty => rfl
  | step _ _ _ _ _ effect _ ih => exact ih.trans (no_effect effect plain)

theorem Visits.effect (steps : Visits p e little n s b t k) :
    if s.changed = t.changed then k = b
    else s.changed = false ∧ t.changed = true ∧
      Objects.Resizable.Resize 0 b (p.after e) true (true,k) := by
  induction steps with
  | empty => rw [ite_eq_left rfl]
  | @step len before s after m z out _ _ _ _ _ effect _ ih =>
    cases update : due p s with
    | false =>
      rw [Effect,update] at effect
      have eq : after = before := effect
      rw [State.next,update] at ih
      dsimp only at ih
      rw [Bool.or_false] at ih
      subst after
      exact ih
    | true =>
      have fresh : s.changed = false := by
        cases status : s.changed with
        | false => rfl
        | true => rw [only_once p s status] at update; cases update
      rw [State.next,update,fresh] at ih
      change (if true = z.changed then _ else true = false ∧ _) at ih
      rw [Effect,update] at effect
      cases final : z.changed with
      | false =>
        rw [final,ite_eq_right (by decide : true ≠ false)] at ih
        cases ih.1
      | true =>
        rw [final,ite_eq_left rfl] at ih
        rw [fresh,ite_eq_right (by decide : false ≠ true)]
        subst out
        exact ⟨rfl,rfl,effect⟩

theorem simulate (pre : Prefix (engine p e) [] n v s w t)
    (ready : Ready e little s b) (allowed : p.after e ≤ 20*e.bytes) :
    ∃ k, Visits p e little n s b t k ∧ Ready e little t k := by
  induction pre generalizing b with
  | zero => exact ⟨b,.empty,ready⟩
  | @more s u val out next n v w t got ran _ _ ih =>
    obtain ⟨size,seen,lt,assigned,same⟩ := item got
    subst u
    subst val
    change body p e (.num (s.current p)) s = (out,next) at ran
    rw [body] at ran
    cases ran
    obtain ⟨room,loaded,projected⟩ := read ready seen lt
    obtain ⟨changed,effect,nextReady⟩ := transfer ready allowed (s.current p)
    obtain ⟨k,rest,last⟩ := ih nextReady
    exact ⟨k,.step seen lt room loaded projected effect rest,last⟩

end JsProof.Test262.ForOf.Resize

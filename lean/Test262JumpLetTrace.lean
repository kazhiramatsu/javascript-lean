import Test262JumpLetCell
import Test262JumpCatchRoute
import Test262LabelBreakStep
import NumberOrder

/-!
A successful iteration first stores the body effects, then copies the lexical cell if LoopContinues holds. Tests compare binary64 Numbers. All postfix increments in all visited prefixes are provably exact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpLet
open GeneratorMeta (V)
open Values (Number)

abbrev Action := TryFlow.Action Frame V

def machine (limit : Nat) (ls : List String) (action : Action) : TryLoop.Loop Frame V :=
  ⟨fun s => some ((Number.ofNat s.index).lt (Number.ofNat limit)),
   TryLoop.adapt ls action, fun s => some s.copy⟩

def Progress (width : Nat) (ls : List String) (action : Action) : Prop :=
  ∀ (s : Frame) (prior : V), ∃ (r : TryFlow.Result V) (v : V),
    action s = some (r,s.bump width) ∧ TryLoop.carry prior (TryLoop.route ls r) = some v

theorem progress_trace {w ls action limit} (ok : Progress w ls action)
    (fits : limit ≤ 2^53) (n : Nat) (s : Frame) (endAt : s.index+n = limit)
    (previous : V) :
    ∃ z, TryLoop.Trace (machine limit ls action) (n+1) true previous s
      (.normal (some z),advance w n s) := by
  induction n generalizing s previous with
  | zero =>
    have eq : s.index = limit := endAt
    have done : (machine limit ls action).condition true s = some false := by
      change some ((Number.ofNat s.index).lt (Number.ofNat limit)) = _
      rw [eq,Number.natural_lt fits fits,decide_eq_false (Nat.lt_irrefl limit)]
    exact ⟨previous,.done (.stopped done)⟩
  | succ n ih =>
    have early : s.index < limit := by
      rw [← endAt];exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have enter : (machine limit ls action).condition true s = some true := by
      change some ((Number.ofNat s.index).lt (Number.ofNat limit)) = _
      rw [Number.natural_lt (Nat.le_trans (Nat.le_of_lt early) fits) fits,decide_eq_true early]
    have next : (s.next w).index+n = limit := by
      change s.index+1+n = _
      rw [Nat.add_assoc,Nat.add_comm 1 n];exact endAt
    obtain ⟨r,v,raw,move⟩ := ok s previous
    obtain ⟨z,rest⟩ := ih (s.next w) next v
    have step : TryLoop.Step (machine limit ls action) true previous s (.more v (s.next w)) :=
      .more enter (TryLoop.routed (ls := ls) raw) move rfl
    exact ⟨z,.more step rest⟩

def ExactIncrement (i : Nat) : Prop :=
  (Number.ofNat i).finiteUnits = some (false,i * 2^1074) ∧
  (Number.ofNat (i+1)).finiteUnits = some (false,i * 2^1074 + 2^1074)

theorem successor {i : Nat} (small : i+1 ≤ 2^53) : ExactIncrement i := by
  obtain ⟨before,_,after⟩ := LabelBreak.add_units small
  rw [Nat.one_mul] at after
  exact ⟨before,after⟩

theorem exact_prefix {w limit i : Nat} (fits : limit ≤ 2^53)
    (small : limit*w ≤ 2^53) (early : i < limit) :
    let current := advance w i (initial 0)
    ExactIncrement current.index ∧ ∀ j, j < w → ExactIncrement (current.total+j) := by
  obtain ⟨index,total,_⟩ := counts w i (initial 0)
  rw [show (initial 0).index = 0 from rfl,Nat.zero_add] at index
  rw [show (initial 0).total = 0 from rfl,Nat.zero_add] at total
  dsimp only
  rw [index,total]
  refine ⟨successor (Nat.le_trans early fits),?_⟩
  intro j step
  have bound := Nat.le_trans (Nat.mul_le_mul_right w early) small
  rw [Nat.succ_mul] at bound
  apply successor
  rw [Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_left step _) bound

end JsProof.Test262.JumpLet

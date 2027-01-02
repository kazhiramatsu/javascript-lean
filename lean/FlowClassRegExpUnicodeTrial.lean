import FlowClassRegExpUnicodeGuards

/-! Expose the loop head, String.fromCharCode and the conditional
    call. The singleton premise forces an exact index below 2^16.
    This is sufficient for the post-increment even at the last index. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpUnicodeLoop.GuardFlow
open Flow (Runs)
open Flow.Linear (machine effect sequence Confirms expectTrue)
open StringScripts (World)
open StringScripts.StringFlow (Code)
open Values (Text Number)
open Objects.ArraySort (lex)
open RegExpUnicodeError (Extends preserved next start)
variable {h t : World} {s : Text}

open Objects.Strings.Series (fromCode single addition)
open Flow.Linear (insist fetch)
variable {b : Body} {n : Nat}

def bounded (b : Body) (n : Nat) := (Number.ofNat n).le (.ofNat b.high)

def head (b : Body) (n : Nat) : Code Text :=
  insist (bounded b n) <| insist (decide (n < 65536)) <|
    fetch (fromCode (.ofNat n)) fun unit => .done unit

theorem head_iff :
    Runs machine (head b n) h s t ↔ Increment b n ∧ s = [n] ∧ t = h := by
  constructor
  · intro ok
    rw [head] at ok
    cases before : bounded b n with
    | false => rw [before] at ok; cases ok
    | true =>
      rw [before] at ok
      cases small : decide (n < 65536) with
      | false => rw [small] at ok; cases ok
      | true =>
        have bound := of_decide_eq_true small
        have singleton := single bound
        rw [small,singleton.2.2.2] at ok
        cases ok
        exact ⟨⟨before,singleton,addition bound⟩,rfl,rfl⟩
  rintro ⟨⟨before,singleton,_⟩,rfl,rfl⟩
  have bound : n < 65536 := by
    rw [← singleton.2.2.1]
    exact Nat.mod_lt _ (by decide)
  rw [head,bounded,before,decide_eq_true bound,singleton.2.2.2]
  exact .done

def trial (b : Body) (n : Nat) : Code Unit :=
  (head b n).bind fun chars =>
    (screen chars b.guards).bind fun yes =>
      if yes then RegExpUnicodeError.ErrorFlow.row ⟨b.before ++ chars ++ b.after,some [117]⟩
      else .done ()

inductive Trial (b : Body) (n : Nat) (h : World) : World → Prop where
  | skip : Increment b n → Guard [n] b.guards false → Trial b n h h
  | check : Increment b n → Guard [n] b.guards true →
      RegExpUnicodeError.Step h (b.request n) → Trial b n h (next h).2

theorem trial_iff (known : Extends h) :
    Runs machine (trial b n) h () t ↔ Trial b n h t := by
  constructor
  · intro ok
    rw [trial,Runs.bind_iff] at ok
    obtain ⟨_,_,read,rest⟩ := ok
    obtain ⟨inc,rfl,rfl⟩ := head_iff.mp read
    obtain ⟨yes,_,probed,action⟩ := Runs.bind_iff.mp rest
    obtain ⟨cond,rfl⟩ := screen_iff.mp probed
    cases yes
    · cases action; exact .skip inc cond
    obtain ⟨hit,rfl⟩ := (RegExpUnicodeError.ErrorFlow.row_iff known).mp action
    exact .check inc cond hit
  intro ok
  cases ok with
  | skip inc cond =>
    exact .bind (head_iff.mpr ⟨inc,rfl,rfl⟩) (.bind (screen_iff.mpr ⟨cond,rfl⟩) .done)
  | check inc cond hit =>
    exact .bind (head_iff.mpr ⟨inc,rfl,rfl⟩) (.bind (screen_iff.mpr ⟨cond,rfl⟩)
      ((RegExpUnicodeError.ErrorFlow.row_iff known).mpr ⟨hit,rfl⟩))

end JsProof.Test262.RegExpUnicodeLoop.GuardFlow

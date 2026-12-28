import Test262RegExpPunctuationLoop

/-! The test compares the actual array entry to a fresh indexed
read or a literal. A negative control may alter the latter. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpPunctuation
open Objects
open Values (Text)
open RegExpSweep (Names Input Declared start Written text num)
open Objects.RegExpPunctuation (punctuation)
open Strings.WordPattern (At)
open RegExpModifier (initial)

structure Program where
  names : Names
  input : Input
  message : Option Text
  expected : Option Text
  deriving Lean.ToExpr

def admissible (p : Program) :=
  fresh p.names && Strings.allowed p.input.value &&
    decide (p.input.value.length ≤ Arrays.maxLength) &&
    p.input.value.all punctuation && messageFits p.message

theorem admissible_ok (ok : admissible p = true) :
    fresh p.names = true ∧ Supported p.input.value p.message := by
  obtain ⟨before,msg⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨rest,chars⟩ := Bool.and_eq_true_iff.mp before
  obtain ⟨layout,size⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨vars,valid⟩ := Bool.and_eq_true_iff.mp layout
  exact ⟨vars,valid,of_decide_eq_true size,chars,msg⟩

def checkValue (want : Option Text) (u : Nat) := decide (want.getD [u] = [u])

theorem every (s : Text) (want : Option Text) :
    s.all (checkValue want) = true ↔ ∀ k u, At s k u → text [u] = text (want.getD [u]) := by
  constructor
  · intro all k u occurs
    induction occurs with
    | head => exact congrArg text (of_decide_eq_true (Bool.and_eq_true_iff.mp all).1).symm
    | tail _ ih => exact ih (Bool.and_eq_true_iff.mp all).2
  · intro all
    induction s with
    | nil => rfl
    | cons u xs ih =>
      rw [List.all_cons,Bool.and_eq_true_iff]
      refine ⟨?_,ih (fun k v h => all _ _ (.tail h))⟩
      have eq := all 0 u .head
      unfold text at eq
      injection eq with values
      injection values with s
      exact decide_eq_true s.symm

def check (p : Program) := admissible p && p.input.value.all (checkValue p.expected)

def Verified (p : Program) :=
  ∃ e a b t f, Declared (keys p.names) start e ∧
    Input.Evaluated initial.heap p.input p.input.value ∧
    Written e p.names.s (text p.input.value) a ∧ Written a p.names.k (num 0) b ∧
    Loop p.names p.input.value p.message 0 initial b t f ∧ RegExpGlyph.Frame t.heap ∧
    Enter p.names p.input.value p.input.value.length f ∧
    ∀ k u, At p.input.value k u → text [u] = text (p.expected.getD [u])

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨enabled,seen⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨vars,supported⟩ := admissible_ok enabled
  obtain ⟨e,env,ready⟩ := declared vars
  obtain ⟨a,b,left,right,start⟩ := first ready p.input.value
  obtain ⟨t,f,run,frame,final⟩ := loop supported RegExpGlyph.start start (Nat.zero_add _)
  exact ⟨e,a,b,t,f,env,Input.evaluated supported.valid _,left,right,run,frame,final,
    (every _ _).mp seen⟩

def Disagrees (want : Option Text) (s : Text) :=
  ∃ k u, At s k u ∧ text [u] ≠ text (want.getD [u]) ∧
    ∀ j v, j < k → At s j v → text [v] = text (want.getD [v])

theorem first_error {s : Text} (bad : s.all (checkValue want) = false) :
    Disagrees want s := by
  induction s with
  | nil => cases bad
  | cons u xs ih =>
    rw [List.all_cons] at bad
    cases first : checkValue want u with
    | false =>
      refine ⟨0,u,.head,?_,fun _ _ less _ => False.elim (Nat.not_lt_zero _ less)⟩
      intro same
      unfold text at same
      injection same with values
      injection values with eq
      have yes : checkValue want u = true := decide_eq_true eq.symm
      rw [yes] at first
      cases first
    | true =>
      rw [first,Bool.true_and] at bad
      obtain ⟨k,v,atK,diff,earlier⟩ := ih bad
      refine ⟨k+1,v,.tail atK,diff,?_⟩
      intro j w less found
      cases found with
      | head => exact congrArg text (of_decide_eq_true first).symm
      | tail h => exact earlier _ _ (Nat.lt_of_succ_lt_succ less) h

theorem rejected (ok : admissible p = true) (bad : check p = false) :
    Disagrees p.expected p.input.value ∧ ¬ Verified p := by
  rw [check,ok,Bool.true_and] at bad
  refine ⟨first_error bad,?_⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,same⟩
  rw [(every _ _).mpr same] at bad
  cases bad

end JsProof.Test262.RegExpPunctuation

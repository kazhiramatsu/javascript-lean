import FlowClassEnumerationTail
import FlowClassRegExpInspect
import Test262RegExpGroupViewArrays

/-! The harness compares the expected literal first. Its second operand
    supplies the loop length. Each visit reads the two elements in order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpGroupView.ArrayFlow
open Objects
open Values (Datum)
open StringScripts (World)
open StringScripts.StringFlow (Code)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms)
open RegExpArray (Pair compare Compared loop Iterated)
open RegExpArray.ArrayFlow (compareAt compare_effect compared_iff sample sample_effect
  saw_iff loopAt loop_effect loop_checked)
open RegExpExecArguments (read Saw)
open Assign (lengthKey)

def verify (p : Pair) (n : Nat) : Code Unit :=
  (((expectTrue (decide (n ≤ Arrays.maxLength))).bind fun _ =>
    compareAt p lengthKey).bind fun _ =>
      sample p.expected lengthKey (.number (.ofNat n))).bind fun _ =>
        loopAt p 0 n

def conditions (h : World) (p : Pair) (n : Nat) :=
  decide (n ≤ Arrays.maxLength) && compare h p lengthKey &&
    read h p.expected lengthKey (.number (.ofNat n)) && loop h p 0 n

theorem verify_effect (p n h) : Confirms h (verify p n) (conditions h p n) :=
  (((Confirms.test ..).conj (compare_effect ..)).conj (sample_effect ..)).conj
    (loop_effect p 0 n h)

theorem verify_iff {h p n t} : Runs machine (verify p n) h () t ↔
    n ≤ Arrays.maxLength ∧ Compared h p lengthKey ∧
      Saw h p.expected lengthKey (.number (.ofNat n)) ∧ Iterated h p n 0 ∧ t = h := by
  rw [(verify_effect ..).run,conditions,Bool.and_eq_true_iff,Bool.and_eq_true_iff,
    Bool.and_eq_true_iff,decide_eq_true_eq,compared_iff,saw_iff]
  constructor
  · rintro ⟨⟨⟨⟨small,both⟩,length⟩,items⟩,rfl⟩
    exact ⟨small,both,length,RegExpArray.iterated small length (Nat.zero_add n) items,rfl⟩
  rintro ⟨small,both,length,steps,rfl⟩
  obtain ⟨k,size,items⟩ := (loop_checked steps).2
  rw [Nat.zero_add] at size
  subst k
  exact ⟨⟨⟨⟨small,both⟩,length⟩,items⟩,rfl⟩

theorem fits {xs i h t} (built : Enumerate.Created factory h (elements xs) i t) :
    xs.length ≤ Arrays.maxLength := by
  obtain ⟨o,_,hit⟩ := built.shape
  rw [Arrays.literal,List.length_map,elements,List.length_map] at hit
  by_cases ok : xs.length ≤ Arrays.maxLength
  · exact ok
  rw [ite_eq_right ok] at hit
  cases hit

end JsProof.Test262.RegExpGroupView.ArrayFlow

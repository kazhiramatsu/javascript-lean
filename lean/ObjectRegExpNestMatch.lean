import ObjectRegExpNest
import ObjectRegExpContextExec

/-! The continuation of each surrounding group receives the same
end position and captures the whole word. This symbolic calculation
avoids evaluating a deep concrete expression during replay. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpNest
open Values (Text)
open RegExpCore (Cursor Continue Hit initial compile)
open RegExpContext (Rule Tried)

def labels (s : Text) (i : Nat) : Nat → List (Nat × Text)
  | 0 => []
  | n+1 => (i,s) :: labels s (i+1) n

def finish (s : Text) (i n : Nat) : Cursor := ⟨s.length,[],labels s i n⟩

def result (s : Text) (n : Nat) : Hit := ⟨initial 0 s,finish s 1 n⟩

theorem words (s : Text) (j : Nat) (k : Continue) :
    compile false (wordPattern s) (initial j s) k = k (initial (j+s.length) []) := by
  induction s generalizing j with
  | nil => rfl
  | cons c s ih =>
    rw [wordPattern,compile,RegExpCore.sequence,compile,RegExpCore.character]
    change (if (RegExpPunctuation.singleton c).accepts false c then
      compile false (wordPattern s) (initial (j+1) s) k else none) = _
    rw [RegExpPunctuation.accepts,decide_eq_true rfl,ite_eq_left rfl,ih,Nat.succ_add]
    rfl

theorem stored (s : Text) (i n : Nat) :
    (initial 0 s).store i (finish s (i+1) n) = finish s i (n+1) := by
  have whole : (initial 0 s).substring (finish s (i+1) n) = s := by
    change s.take (s.length-0) = s
    rw [Nat.sub_zero,List.take_length]
  rw [Cursor.store,whole];rfl

theorem matched (s : Text) (g : Bool) (i n : Nat) (k : Continue) :
    compile false (nested s g i n) (initial 0 s) k = k (finish s i (captures g n)) := by
  induction n generalizing i k with
  | zero =>
    rw [nested,words,Nat.zero_add]
    cases g <;> rfl
  | succ n ih =>
    cases g with
    | false => exact ih i k
    | true =>
      rw [nested,compile,RegExpCore.capture,ih,stored]
      rfl

theorem captured (s : Text) {n j : Nat} (small : j < n) (i : Nat) :
    (finish s i n).slot (i+j) = some s := by
  unfold Cursor.slot
  change ((labels s i n).find? (fun p => p.1 == i+j)).map Prod.snd = _
  induction n generalizing i j with
  | zero => cases small
  | succ n ih =>
    rw [labels,List.find?_cons]
    cases j with
    | zero =>
      dsimp only
      rw [show (i == i+0) = true from Nat.beq_refl i];rfl
    | succ j =>
      have no : (i == i+j.succ) = false := by
        cases h : i == i+j.succ with
        | false => rfl
        | true => exact False.elim ((Nat.ne_of_lt
            (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _))) (Nat.eq_of_beq_eq_true h))
      dsimp only
      rw [no,Nat.add_succ,← Nat.succ_add]
      exact ih (Nat.lt_of_succ_lt_succ small) (i+1)

theorem full (s : Text) (n : Nat) : (result s n).full = .primitive (.text s) := by
  change Value.primitive (.text (s.take (s.length-0))) = _
  rw [Nat.sub_zero,List.take_length]

theorem numbered (s : Text) (lt : j < n) :
    (result s n).stop.value (j+1) = .primitive (.text s) := by
  change (finish s 1 n).value _ = _
  rw [Cursor.value,Nat.add_comm j 1,captured s lt]

def rule (s : Text) (g : Bool) (n : Nat) : Rule :=
  ⟨.basic (nested s g 1 n),captures g n,false,false,{}⟩

theorem selection (s : Text) (g : Bool) (n : Nat) (v : Values.Number) :
    (rule s g n).Selected s v (some (result s (captures g n))) := by
  apply Tried.found
  exact matched s g 1 n some

end JsProof.Objects.RegExpNest

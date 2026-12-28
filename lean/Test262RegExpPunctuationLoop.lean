import Test262RegExpPunctuationEnv
import Test262RegExpPunctuationExec

/-! A counted for-loop, with a fresh RegExp and result array on
each iteration. Repeated indexed accesses read the immutable primitive
input. The second assertion reads element zero from the current array. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpPunctuation
open Objects
open Values (Text Number)
open Objects.RegExpPunctuation (punctuation)
open StringFlags (Realm)
open Strings.WordPattern (At)
open TopLevel (Env)
open RegExpSweep (Names Length Read Written Increment text num)
open RegExpGlyph (Frame)

inductive Loop (x : Names) (s : Text) (m : Option Text) :
    Nat → Realm → Env → Realm → Env → Prop
  | done {r : Realm} : Enter x s s.length e → Length s r.heap →
      (Number.ofNat s.length).lt (.ofNat s.length) = false → Loop x s m s.length r e r e
  | next {r u : Realm} : Enter x s k e → Length s r.heap →
      (Number.ofNat k).lt (.ofNat s.length) = true →
      Indexed r.heap s k v → Matched r s k v j u →
      Written e x.r (.object j) a → Read a x.r (.object j) →
      Read a x.s (text s) → Read a x.k (num k) →
      Indexed u.heap s k v → Message u.heap v m →
      Increment x a b k → Loop x s m (k+1) u b t f → Loop x s m k r e t f

structure Supported (s : Text) (m : Option Text) : Prop where
  valid : Strings.allowed s = true
  size : s.length ≤ Arrays.maxLength
  characters : s.all punctuation = true
  msg : messageFits m = true

theorem eligible {s : Text} (all : s.all punctuation = true) (occurs : At s i u) :
    punctuation u = true := by
  induction occurs with
  | head => exact (Bool.and_eq_true_iff.mp all).1
  | tail _ ih => exact ih (Bool.and_eq_true_iff.mp all).2

theorem loop {r : Realm} (support : Supported s m) (known : Frame r.heap)
    (enter : Enter x s k e) (remaining : k+n = s.length) :
    ∃ t f, Loop x s m k r e t f ∧ Frame t.heap ∧ Enter x s s.length f := by
  induction n generalizing r k e with
  | zero =>
    have eq : k = s.length := remaining
    subst k
    refine ⟨r,e,.done enter (RegExpSweep.length _ support.valid support.size _) ?_,known,enter⟩
    rw [compare support.size (Nat.le_refl _),decide_eq_false (Nat.lt_irrefl _)]
  | succ n ih =>
    have next : k+1+n = s.length := by rw [Nat.succ_add];exact remaining
    have bound : k < s.length := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq next)
    have occurrence := found_at bound
    have good := eligible support.characters occurrence
    obtain ⟨j,u,asserted,after⟩ := matched known support.valid occurrence good
    obtain ⟨a,write,stored⟩ := enter.bind j
    have safe : k+1 ≤ 2^53 := Nat.le_trans bound (Nat.le_trans support.size (by decide))
    obtain ⟨inc,vars⟩ := stored.increment safe
    obtain ⟨t,f,rest,frame,endState⟩ := ih after (reenter vars) next
    have seen := indexed u.heap support.valid support.size occurrence
    have test := (compare support.size (Nat.le_of_lt bound)).trans (decide_eq_true bound)
    exact ⟨t,f,.next enter (RegExpSweep.length _ support.valid support.size _) test
      (indexed r.heap support.valid support.size occurrence) asserted write stored.receiver.read
      stored.input.read stored.count.read seen (message _ good support.msg) inc rest,frame,endState⟩

end JsProof.Test262.RegExpPunctuation

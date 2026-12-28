import Test262RegExpShieldDescriptor
import NumberOrder

/-! Specialize a for-let loop with a zero start, a fixed small
upper bound and a prefix increment. Exact integer values fix the
comparison, property index and next iteration value. Distinct
closures are installed at each index. Later iterations preserve
earlier entries, including the first poisoned index. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpShield
open Objects
open Objects.RegExpShield (descriptor)
open Values (Number)
open StringScripts (World)
open Assign (indexKey)

def fill : Nat → Nat → World → Option World
  | 0,_,h => some h
  | n+1,i,h => do fill n (i+1) (← define i h)

def Increment (i : Nat) :=
  (Number.ofNat i).finiteUnits = some (false,i * 2^1074) ∧
  (Number.ofNat (i+1)).finiteUnits = some (false,i * 2^1074 + 2^1074)

theorem increment (bound : i < Arrays.maxLength) : Increment i := by
  have small : i+1 ≤ 2^53 := Nat.le_trans bound (by decide)
  exact ⟨Number.natural_exact (Nat.le_of_succ_le small),
    by rw [Number.natural_exact small,Nat.succ_mul]⟩

inductive Iterated (limit : Nat) : Nat → World → World → Prop where
  | done : (Number.ofNat limit).lt (.ofNat limit) = false → Iterated limit limit h h
  | next : i < limit → (Number.ofNat i).lt (.ofNat limit) = true →
      (indexKey i).arrayIndex = some i → Defined i h u → Increment i →
      Iterated limit (i+1) u t → Iterated limit i h t

theorem iterated (small : limit ≤ Arrays.maxLength) (bound : i+n = limit)
    (ok : fill n i h = some t) : Iterated limit i h t := by
  have safe : limit ≤ 2^53 := Nat.le_trans small (by decide)
  induction n generalizing i h with
  | zero =>
    change i = limit at bound
    subst i
    cases ok
    exact .done (by rw [Number.natural_lt safe safe,decide_eq_false (Nat.lt_irrefl _)])
  | succ n ih =>
    rw [fill] at ok
    obtain ⟨u,step,rest⟩ := Assign.bind_some_iff.mp ok
    have less : i < limit := by rw [← bound];exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    have size := Nat.lt_of_lt_of_le less small
    have lo : i ≤ 2^53 := Nat.le_trans (Nat.le_of_lt less) safe
    refine .next less ?_ (Arrays.indexKey_parses size) (defined step) (increment size)
      (ih ?_ rest)
    · rw [Number.natural_lt lo safe,decide_eq_true less]
    · rw [Nat.add_right_comm];exact bound

theorem Iterated.prior {b : Object} (ok : Iterated limit i h t) (small : limit ≤ Arrays.maxLength)
    (old : h.node 1 = some b) (less : j < i) :
    ∃ a, t.node 1 = some a ∧ a.own (indexKey j) = b.own (indexKey j) := by
  induction ok generalizing b with
  | done => exact ⟨_,old,rfl⟩
  | next bound _ _ step _ _ ih =>
    obtain ⟨a,node,same⟩ := step.prior old (Nat.lt_of_lt_of_le bound small) less
    obtain ⟨final,built,preserved⟩ := ih node (Nat.lt_succ_of_lt less)
    exact ⟨final,built,preserved.trans same⟩

def Poisoned (h : World) (i : Nat) :=
  ∃ o g s, h.node 1 = some o ∧ o.own (indexKey i) = some (descriptor g s) ∧ Trap g s

theorem Iterated.poisoned (ok : Iterated limit i h t) (small : limit ≤ Arrays.maxLength)
    (lo : i ≤ j) (hi : j < limit) : Poisoned t j := by
  induction ok with
  | done => exact False.elim (Nat.not_lt_of_ge lo hi)
  | @next i h u v _ _ _ step _ tail ih =>
    by_cases same : i = j
    · subst j
      obtain ⟨_,a,_,_,_,_,node,slot,_⟩ := step.installed
      obtain ⟨o,seen,kept⟩ := tail.prior small node (Nat.lt_succ_self _)
      exact ⟨o,_,_,seen,kept.trans slot,step.callbacks⟩
    · exact ih (Nat.lt_of_le_of_ne lo same)

theorem Poisoned.hole {o : Object} (ok : Poisoned h j) (frame : RegExpTemplate.Frame)
    (read : h.node i = some o) (hole : o.own (indexKey j) = none)
    (proto : o.prototype = some 1) (v : Objects.Value) :
    Get (RegExpTemplate.native frame).getter h i (indexKey j) (.object i) 2
      (StringScripts.raiseError h) ∧
    Set (RegExpTemplate.native frame).setter h i (indexKey j) v (.object i) 2
      ((StringScripts.raiseError h).map fun _ => true) := by
  obtain ⟨_,g,s,node,slot,trap⟩ := ok
  have calls := armed trap frame (.object i) v h
  constructor
  · rw [← calls.1]
    exact Objects.RegExpShield.get_hole read hole proto node slot _
  · rw [← calls.2]
    exact Objects.RegExpShield.set_hole read hole proto node slot _ v

end JsProof.Test262.RegExpShield

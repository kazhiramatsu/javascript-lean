import Test262RegExpMatchDepthExpected

/-! The pinned deepEqual.js array branch compares length and indexed
elements recursively. Extra own properties such as groups are not
visited by that branch. A successful undefined comparison also
certifies presence on both sides, excluding accidental array holes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMatchDepth
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open Assign (indexKey lengthKey)
open RegExpGroupView (child Child accessed)
open RegExpIndexView (absent Absent absent_slot)

def sameSlot (h : World) (a b : ObjectId) (n : Nat) : Option (Nat × Nat) → Bool
  | none => absent h a n && absent h b n
  | some (x,y) =>
    match child h a (indexKey n), child h b (indexKey n) with
    | some i, some j =>
      aligned h i j lengthKey 2 && aligned h i j (indexKey 0) x &&
      aligned h i j (indexKey 1) y
    | _, _ => false

inductive SameSlot (h : World) (a b : ObjectId) (n : Nat) : Option (Nat × Nat) → Prop where
  | missing : Absent h a n → Absent h b n → SameSlot h a b n none
  | pair : Child h a (indexKey n) i → Child h b (indexKey n) j →
      Aligned h i j lengthKey 2 → Aligned h i j (indexKey 0) x →
      Aligned h i j (indexKey 1) y → SameSlot h a b n (some (x,y))

theorem same_slot (ok : sameSlot h a b n q = true) : SameSlot h a b n q := by
  cases q with
  | none =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    exact .missing (absent_slot l) (absent_slot r)
  | some v =>
    obtain ⟨x,y⟩ := v
    rw [sameSlot] at ok
    split at ok
    next i j l r =>
      obtain ⟨pre,stop⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨size,start⟩ := Bool.and_eq_true_iff.mp pre
      exact .pair (accessed l) (accessed r) (aligned_ok size) (aligned_ok start)
        (aligned_ok stop)
    next => cases ok

def entries (h : World) (a b : ObjectId) : Nat → Expected → Bool
  | _,[] => true
  | n,q::rest => sameSlot h a b n q && entries h a b (n+1) rest

inductive Entries (h : World) (a b : ObjectId) : Nat → Expected → Prop where
  | empty : Entries h a b n []
  | next : SameSlot h a b n q → Entries h a b (n+1) rest → Entries h a b n (q::rest)

theorem entries_ok (ok : entries h a b n qs = true) : Entries h a b n qs := by
  induction qs generalizing n with
  | nil => exact .empty
  | cons q qs ih =>
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp ok
    exact .next (same_slot first) (ih tail)


end JsProof.Test262.RegExpMatchDepth

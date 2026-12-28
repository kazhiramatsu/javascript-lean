import Test262RegExpColumnsArray
import ObjectStringSeriesUnits

/-! Each loop step reads length, reads the current pattern, creates
the receiver, looks up exec and reads the current subject. The comparison
reads that subject again on the heap returned by exec. The numeric
counter is exact throughout, including the first failing loop guard. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpColumns
open Objects
open Values (Text Number)
open StringFlags (Realm create)
open RegExpGlyph (Frame valid hit request invocation result skip afterRow create_rx)
open RegExpModifier (Entered entered)
open RegExpContext (Invoked)
open RegExpGuard (Skipped)
open RegExpSteps (ops)
open RegExpArray (guardAt)
open Strings.Series (Sum addition)

def scan : List Text → List Text → Bool
  | [],[] => true
  | s :: ss,[c] :: cs => valid s c && scan ss cs
  | _,_ => false

structure Row (p : Pair) (r : Realm) (i : Nat) (s : Text) (c : Nat) : Prop where
  source : Entry r.heap p.patterns i s
  constructor : Entered r (request s) (RegExpGlyph.literal c) (create r []).1 (create r []).2
  input : Entry (create r []).2.heap p.subjects i [c]
  actual : Invoked (RegExpGlyph.literal c).rule (create r []).1 .exec (.text [c])
    (create r []).2.heap
    (.normal (some (result c (create r []).2.heap).1),(afterRow r c).heap)
  expected : Entry (afterRow r c).heap p.subjects i [c]
  unchanged : Skipped (afterRow r c).heap (some (result c (create r []).2.heap).1) 0 [c]

inductive Loop (p : Pair) (n : Nat) : Realm → Nat → Bool → Realm → Bool → Prop where
  | done {r : Realm} : Length r.heap p.patterns n → guardAt n n = false → Loop p n r n b r b
  | more {r : Realm} : Length r.heap p.patterns n → guardAt i n = true → Row p r i s c →
      Sum i 1 → Loop p n (afterRow r c) (i+1) b u last → Loop p n r i b u last

theorem stable (ok : Loop p n r i b u last) : last = b := by
  induction ok with
  | done => rfl
  | more _ _ _ _ _ ih => exact ih

theorem row {r : Realm} (old : Stored r.heap p t) (fits : Fits t)
    (high : i < t.patterns.length) (left : t.patterns.drop i = s :: ss)
    (right : t.subjects.drop i = [c] :: cs) (ok : valid s c = true) :
    Row p r i s c ∧ Stored (afterRow r c).heap p t := by
  have cap : t.patterns.length ≤ Arrays.maxLength := Nat.le_trans fits.1 (by decide)
  have small : t.subjects.length ≤ Arrays.maxLength := Nat.le_trans (Nat.le_of_eq fits.2) cap
  have idx := Nat.lt_of_lt_of_le high cap
  have exec : Stored (create r []).2.heap p t := old.grow StringFlags.literal
  have after : Stored (afterRow r c).heap p t :=
    exec.grow (RegExpCore.array ops.arrayPrototype [c] 0 (hit c))
  have made := entered (create_rx old.frame ok)
  have unit := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  exact ⟨⟨retrieved old.left cap idx left,made,retrieved exec.right small idx right,
    invocation exec.frame made.receiver unit,retrieved after.right small idx right,
    skip c (create r []).2.heap⟩,after⟩

theorem loop {r : Realm} (old : Stored r.heap p t) (fits : Fits t)
    (left : t.patterns.drop i = xs) (right : t.subjects.drop i = ys)
    (count : i + xs.length = t.patterns.length) (ok : scan xs ys = true) :
    ∃ u, Loop p t.patterns.length r i true u true ∧ Stored u.heap p t := by
  have limit : t.patterns.length ≤ 2^53 := Nat.le_trans fits.1 (by decide)
  induction xs generalizing r i ys with
  | nil =>
    have eq : i = t.patterns.length := count
    subst i
    exact ⟨r,.done (measured old.left) (by
      rw [guardAt,Number.natural_lt limit limit,decide_eq_false (Nat.lt_irrefl _)]),old⟩
  | cons s ss ih =>
    match ys with
    | [c] :: cs =>
      obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
      have len : i+1+ss.length = t.patterns.length := by
        rw [Nat.succ_add,← Nat.add_succ];exact count
      have high : i < t.patterns.length := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq len)
      obtain ⟨one,next⟩ := row old fits high left right first
      obtain ⟨u,more,done⟩ := ih next (cell left).2 (cell right).2 len rest
      refine ⟨u,.more (measured old.left) ?_ one (addition (Nat.le_trans high fits.1)) more,done⟩
      rw [guardAt,Number.natural_lt (Nat.le_trans (Nat.le_of_lt high) limit) limit,decide_eq_true high]
    | [] | [] :: _ | (_ :: _ :: _) :: _ => cases ok

end JsProof.Test262.RegExpColumns

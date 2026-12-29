import Test262StringUnitsTable

/-!
The checked loop tests the current binary64 index against the inclusive endpoint, runs both indexed reads, then adds one exactly. Every proof reaches a failing condition at the unique endpoint. Executable checking traverses the lists once.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringUnits
open Values (Text Number)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Heap Object Descriptor)
open Objects.Strings.Series (fromCode single addition Sum Singleton)
open AnnexProperty (allowed permit)

open Objects.Assign (indexKey)
open Objects.Arrays (maxLength indexKey_parses)
open Objects.Strings.Series (exact_bound)

def test (p : Table) (i : Nat) : Bool :=
  (Number.ofNat i).le (.ofNat p.last)

inductive Iterate (p : Table) : Nat → Nat → Prop
  | stop (endTest : test p i = false) : Iterate p i i
  | next (active : test p i = true) (key : (indexKey i).arrayIndex = some i)
      (checks : PairAt p i) (increment : Sum i 1)
      (rest : Iterate p (i+1) n) : Iterate p i n

theorem Iterate.deterministic (a : Iterate p i n) (b : Iterate p i m) : n = m := by
  induction a generalizing m with
  | stop done =>
    cases b with
    | stop => rfl
    | next active => cases active.symm.trans done
  | next active _ _ _ _ ih =>
    cases b with
    | stop done => cases active.symm.trans done
    | next _ _ _ _ more => exact ih more

structure Complete (p : Table) : Prop where
  bound : p.last < 65536
  length : p.xs.length = p.last + 1
  paired : Matches p.column.convert p.xs p.ys

theorem Complete.active (ok : Complete p) (inside : i ≤ p.last) :
    test p i = true ∧ (indexKey i).arrayIndex = some i ∧ PairAt p i ∧ Sum i 1 := by
  have small := exact_bound (Nat.le_of_lt ok.bound)
  have upper : i < 65536 := Nat.lt_of_le_of_lt inside ok.bound
  have fits : p.xs.length ≤ maxLength := by
    rw [ok.length]; exact Nat.le_trans ok.bound (by decide)
  have pos : i < p.xs.length := by rw [ok.length];exact Nat.succ_le_succ inside
  exact ⟨(Number.natural_le (Nat.le_trans inside small) small).trans (decide_eq_true inside),
    indexKey_parses (Nat.lt_of_lt_of_le pos fits),pair ok.paired fits pos,addition upper⟩

theorem Complete.exit (ok : Complete p) : test p (p.last+1) = false :=
  (Number.natural_le (exact_bound ok.bound) (exact_bound (Nat.le_of_lt ok.bound))).trans
    (decide_eq_false (Nat.not_succ_le_self _))

theorem Complete.traversal (ok : Complete p) (remaining : Nat)
    (ticks : i + remaining = p.last + 1) : Iterate p i (p.last+1) := by
  induction remaining generalizing i with
  | zero =>
    rw [Nat.add_zero] at ticks
    rw [ticks]
    exact .stop ok.exit
  | succ n ih =>
    have within : i ≤ p.last := Nat.le_trans (Nat.le_add_right i n) (Nat.le_of_eq (Nat.succ.inj ticks))
    obtain ⟨testTrue,key,checks,add⟩ := ok.active within
    have rest : (i+1) + n = p.last + 1 := by rw [Nat.succ_add];exact ticks
    exact .next testTrue key checks add (ih rest)

theorem Complete.loop (ok : Complete p) : Iterate p 0 (p.last+1) :=
  ok.traversal _ (Nat.zero_add _)

theorem Complete.result (ok : Complete p) (run : Iterate p 0 n) :
    n = p.xs.length ∧ n = p.ys.length := by
  have final := run.deterministic ok.loop
  exact ⟨final.trans ok.length.symm,final.trans (ok.length.symm.trans ok.paired.length)⟩

def execute (p : Table) : Option Unit := do
  guard (p.last < 65536)
  guard (p.xs.length = p.last+1)
  compare p.column.convert p.xs p.ys

theorem execute_iff : execute p = some () ↔ Complete p ∧ Iterate p 0 (p.last+1) := by
  constructor
  · intro ok
    obtain ⟨_,small,ok⟩ := unpack ok
    obtain ⟨_,size,ok⟩ := unpack ok
    have all : Complete p := ⟨allowed small,allowed size,compare_iff.mp ok⟩
    exact ⟨all,all.loop⟩
  · rintro ⟨all,_⟩
    exact repack (permit all.bound) (repack (permit all.length) (compare_iff.mpr all.paired))

end JsProof.Test262.StringUnits

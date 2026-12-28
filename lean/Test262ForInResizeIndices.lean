import Test262ForOfResizeScript

/-!
ECMA-262 edition 16 §§10.4.5 and 14.7.5.9. TypedArray
[[OwnPropertyKeys]] has a prescribed order. EnumerateObjectProperties
exempts a TypedArray from the CreateForInIterator order condition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInResize
open JsProof.Objects.TypedArrays (Element View Witness)
open JsProof.Values (Text)
open GeneratorMeta (ascii)
open ForOf.Resize (constructors)

structure Program where
  size : Nat
  maximum : Nat
  count : Nat
  expected : Text
  deriving Lean.ToExpr

/-- All constructors share the same backing store. The per-view id
is local to a single outer-loop iteration. -/
def record (p : Program) (e : Element) : Witness :=
  ⟨1,⟨e,0,0,some p.count⟩,.live p.size⟩

/-- This finite profile allocates at most 200 bytes and only admits
length 3. No alignment or size assumption on the rest of the block
is imposed. -/
structure Valid (p : Program) : Prop where
  room : 24 ≤ p.size
  fits : p.size ≤ p.maximum
  small : p.maximum ≤ 200
  count : p.count = 3
  goal : p.expected = ascii "012"

def check (p : Program) := decide (24 ≤ p.size) && decide (p.size ≤ p.maximum) &&
  decide (p.maximum ≤ 200) && decide (p.count = 3) && decide (p.expected = ascii "012")

theorem check_iff {p} : check p = true ↔ Valid p := by
  unfold check
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ => ⟨a,b,c,d,e⟩,
    fun h => ⟨⟨⟨⟨h.room,h.fits⟩,h.small⟩,h.count⟩,h.goal⟩⟩

theorem fits {p} (ok : Valid p) (e : Element) :
    (record p e).view.Fits p.size := by
  apply (Objects.TypedArrays.fixed_iff (count := p.count) rfl).mpr
  change 0 + p.count * e.bytes ≤ p.size
  rw [ok.count]
  exact Nat.le_trans (show 0 + 3 * e.bytes ≤ 24 by cases e <;> decide) ok.room

theorem fixed {p} (ok : Valid p) (e : Element) :
    (record p e).length = some 3 := by
  have h := Objects.TypedArrays.live_length (i := 1) (fits ok e)
  change (record p e).length = some p.count at h
  rw [ok.count] at h
  exact h

def sequence : Nat → List Nat
  | 0 => []
  | n+1 => sequence n ++ [n]

theorem seq_iff (i n : Nat) : i ∈ sequence n ↔ i < n := by
  induction n with
  | zero => exact ⟨fun h => (nomatch h),fun h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    rw [sequence,List.mem_append,List.mem_singleton,ih,Nat.lt_succ_iff_lt_or_eq]

/-- The numeric index list precedes all other property names.
There are no additional own properties for these fresh views. -/
def indices (w : Witness) := sequence (w.length.getD 0)

/-- The integer-indexed [[GetOwnProperty]] succeeds with an enumerable
data descriptor exactly on in-bounds indices. -/
def enumerable (w : Witness) (i : Nat) : Prop := ∃ n, w.length = some n ∧ i < n

theorem indices_iff (w : Witness) (i : Nat) : i ∈ indices w ↔ enumerable w i := by
  unfold indices enumerable
  rw [seq_iff]
  cases h : w.length with
  | none =>
    exact ⟨fun x => absurd x (Nat.not_lt_zero _),fun ⟨_,bad,_⟩ => nomatch bad⟩
  | some n =>
    constructor
    · exact fun yes => ⟨n,rfl,yes⟩
    · rintro ⟨_,eq,yes⟩
      cases eq
      exact yes

theorem ascending {p} (ok : Valid p) (e : Element) :
    indices (record p e) = [0,1,2] := by
  rw [indices,fixed ok]
  rfl

/-- Fresh fixed-length TypedArrays, standard prototype chain and no
mutation. Enumeration must cover every enumerable index exactly once.
No particular order is postulated by this relation. -/
def Allowed (w : Witness) (ks : List Nat) : Prop :=
  ks.Nodup ∧ ∀ i, i ∈ ks ↔ i ∈ indices w ∧ enumerable w i

theorem allowed_iff {p} (ok : Valid p) (e : Element) (ks : List Nat) :
    Allowed (record p e) ks ↔ ks.Nodup ∧ ∀ i, i ∈ ks ↔ i ∈ [0,1,2] := by
  constructor
  · rintro ⟨once,all⟩
    refine ⟨once,fun i => ?_⟩
    rw [all i,← indices_iff,ascending ok]
    exact ⟨And.left,fun x => ⟨x,x⟩⟩
  · rintro ⟨once,all⟩
    refine ⟨once,fun i => ?_⟩
    rw [all i,← indices_iff,ascending ok]
    exact ⟨fun x => ⟨x,x⟩,And.left⟩

theorem primary {p} (ok : Valid p) (e : Element) :
    Allowed (record p e) [0,1,2] :=
  (allowed_iff ok e _).mpr ⟨by decide,fun _ => Iff.rfl⟩

theorem alternative {p} (ok : Valid p) (e : Element) :
    Allowed (record p e) [0,2,1] := by
  refine (allowed_iff ok e _).mpr ⟨by decide,fun i => ?_⟩
  rw [List.mem_cons,List.mem_cons,List.mem_singleton,
    List.mem_cons,List.mem_cons,List.mem_singleton]
  exact ⟨fun t => t.imp_right Or.symm,fun t => t.imp_right Or.symm⟩

end JsProof.Test262.ForInResize

import Test262TypedArrayIndexSetup

/-! Direct lookup in the initialized list agrees with the typed access
on the allocated block. The detached result uses no list or byte read. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayIndex
open Objects
open Values (Number)
open ByteConversions (Column atIndex)

theorem in_range {xs : Column} {i : Nat} : (∃ x, atIndex xs i = some x) ↔ i < xs.length := by
  induction xs generalizing i with
  | nil => exact ⟨(by rintro ⟨_,bad⟩;cases bad),fun bad => False.elim (Nat.not_lt_zero _ bad)⟩
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨fun _ => Nat.zero_lt_succ _,fun _ => ⟨x,rfl⟩⟩
    | succ i => exact (ih (i := i)).trans Nat.succ_lt_succ_iff.symm

def Sample.descriptor (s : Sample) (n : Number) : Option Descriptor := do
  guard (s.detached = false)
  let .ofNat i ← ByteConversions.integer (.number n) | none
  guard (n ≠ .negZero)
  return .fresh (.primitive (← atIndex s.cells i))

variable {s : Sample} {n : Number} {d : Descriptor}

theorem sample_iff : s.descriptor n = some d ↔
    s.detached = false ∧ n ≠ .negZero ∧ ∃ i x,
      NumberOps.Exact (.number n) (Int.ofNat i) ∧
      atIndex s.cells i = some x ∧ d = .fresh (.primitive x) := by
  constructor
  · intro yes
    obtain ⟨_,live,rest⟩ := Assign.bind_some_iff.mp yes
    obtain ⟨z,int,tail⟩ := Assign.bind_some_iff.mp rest
    cases z with
    | negSucc => cases tail
    | ofNat i =>
      obtain ⟨_,sign,lookup⟩ := Assign.bind_some_iff.mp tail
      obtain ⟨x,hit,last⟩ := Assign.bind_some_iff.mp lookup
      cases last
      rw [guard] at live sign
      split at live <;> try cases live
      split at sign <;> try cases sign
      exact ⟨by assumption,by assumption,i,x,ByteConversions.integer_iff.mp int,hit,rfl⟩
  · rintro ⟨live,sign,i,x,number,hit,rfl⟩
    rw [Sample.descriptor,guard,ite_eq_left live]
    dsimp only [Bind.bind,Option.bind]
    rw [ByteConversions.integer_iff.mpr number]
    dsimp only
    rw [guard,ite_eq_left sign,hit];rfl

variable {k : TypedArrays.Element} {f : TypedArrayFamily.Factory} {little : Bool}
    {mem : DataViews.Bytes}

theorem Prepared.matches_some (ok : Prepared s k f little mem) :
    s.descriptor n = some d ↔ (s.snapshot k f little mem).descriptor n = some d := by
  rw [descriptor_iff,sample_iff]
  constructor
  · rintro ⟨live,sign,i,x,integral,seen,rfl⟩
    have less := in_range.mp ⟨x,seen⟩
    refine ⟨i,⟨integral,sign,s.cells.length,?_,less⟩,?_⟩
    · rw [Sample.snapshot,live];exact ok.length
    · rw [ok.liveValue live i seen]
  · rintro ⟨i,valid,rfl⟩
    have live : s.detached = false := by
      obtain ⟨_,alive,_,_⟩ := valid.fits
      cases flag : s.detached with
      | false => rfl
      | true => rw [Sample.snapshot,flag] at alive;cases alive
    obtain ⟨count,length,less⟩ := valid.bound
    rw [Sample.snapshot,live] at length
    have same : s.cells.length = count := Option.some.inj (ok.length.symm.trans length)
    rw [← same] at less
    obtain ⟨x,hit⟩ := in_range.mpr less
    exact ⟨live,valid.sign,i,x,valid.exact,hit,congrArg Descriptor.fresh (ok.liveValue live i hit)⟩

theorem Prepared.matches (ok : Prepared s k f little mem) (n : Number) :
    s.descriptor n = (s.snapshot k f little mem).descriptor n := by
  cases found : s.descriptor n with
  | some d => exact (ok.matches_some.mp found).symm
  | none =>
    cases actual : (s.snapshot k f little mem).descriptor n with
    | none => rfl
    | some d =>
      have conflict := ok.matches_some.mpr actual
      rw [found] at conflict
      cases conflict

end JsProof.Test262.TypedArrayIndex

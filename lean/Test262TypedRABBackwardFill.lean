import Test262TypedRABBackwardRead

/-!
Full-span fills on arbitrary prior bytes. Derive the fill range with
the shared typed primitive conversion, then issue all successful element
stores in increasing order. Each later store preserves earlier cells.
Only literals that round-trip through every enabled Number kind qualify.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABBackward
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness SetRead)
open DataViews (Bytes zeros)
open TypedArrayResize (format)
open Resizable (Block Resize resized)
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (State Memory emitted concrete atIndex)
open IteratorSearch (Edit start update argument)
open ArraySearch (Method Trail)
open KeyedTable.Read (take word datum Reader number)
open IteratorResize.Read (nat)
open TypedArrays.Search (Input Backing Invoked Matched)
open TypedArrayFamily (Family)
open ForOf.Resize (scalar conversion load)

open TypedArrays.Ranges (Runs)
open TypedRange (machine filler)
open ByteConversions (Encoded)

def admissible (v : Nat) := (Family.numeric.elements true).all
  (fun e => ByteConversions.compare (format e) (conversion e v) (scalar e v))

theorem encoded {e : Element} {v : Nat} (member : Family.numeric.contains e = true)
    (ok : admissible v = true) :
    Encoded (format e) (conversion e v) (scalar e v) := by
  rw [admissible,Values.checked_all] at ok
  exact ByteConversions.compare_iff.mp (ok e ((Family.admitted ..).mpr ⟨member,.inl rfl⟩))

theorem numeric {e : Element} (member : Family.numeric.contains e = true) :
    (format e).big = false := by
  cases e <;> first | rfl | cases member

def FillPlan (p : Program) :=
  Runs (machine .numeric p.size) TypedRange.start (.fill p.needle .undef .undef)
    (.normal (.fill (.number (.ofNat p.value)) 0 p.size),TypedRange.start)

theorem full (p : Program) : FillPlan p := by
  have a : Runs (machine .numeric p.size) TypedRange.start (.fill p.needle .undef .undef)
      (.normal (.fill (.number (.ofNat p.value)) (min p.size 0) (min p.size p.size)),TypedRange.start) :=
    TypedArrays.Ranges.runs_iff.mp rfl
  rw [Nat.min_self,Nat.min_eq_right (Nat.zero_le _)] at a
  exact a

inductive Written (e : Element) (le : Bool) (n v : Nat) (h : Bytes) : Nat → Bytes → Prop
  | start : Written e le n v h 0 h
  | more : Written e le n v h k t →
      SetRead (span e n) (format e) le k (conversion e v) (.primitive (scalar e v)) t u →
      Written e le n v h (k+1) u

def block (n : Nat) (e : Element) (h : Bytes) : Block := ⟨n*e.bytes,n*e.bytes,h⟩

theorem stores {n v k : Nat} {e : Element} (le : Bool)
    (literal : Encoded (format e) (conversion e v) (scalar e v))
    (bound : k ≤ n) (h : Bytes) :
    ∃ t, Written e le n v h k t ∧
      ∀ i, i < k → load e le i (block n e t) = .primitive (scalar e v) := by
  induction k with
  | zero => exact ⟨h,.start,fun i lt => (Nat.not_lt_zero i lt).elim⟩
  | succ k ih =>
    obtain ⟨word,nan,enc,dec⟩ := literal
    obtain ⟨t,previous,stored⟩ := ih (Nat.le_trans (Nat.le_succ _) bound)
    obtain ⟨u,write⟩ := (span e n).setRead le (TypedArrayResize.codec e).1 bound enc dec t
    refine ⟨u,.more previous write,?_⟩
    intro i inside
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ inside) with eq|lt
    · subst i
      have observed := write.observed
      rw [TypedArrays.Fixed.get,ite_eq_left (show k < (span e n).count from bound)] at observed
      exact observed
    · obtain ⟨_,_,_,effect,_⟩ := write.effect
      have keep := effect.framed (ForOf.Typed.apart (span e n) le (Nat.ne_of_gt lt))
      exact (congrArg (format e).decode keep).trans (stored i lt)

structure Filled (p : Program) (e : Element) (le : Bool) (prior next : Block) : Prop where
  lookup : TypedRange.Lookup "fill" filler ⟨e,0,none⟩ (.live prior.size)
  layout : next = block p.size e next.data
  length : (view.record e prior).length = some p.size
  converted : (format e).big = false ∧ FillPlan p
  effects : Written e le p.size p.value prior.data p.size next.data
  values : ∀ i, i < p.size → load e le i next = p.needle

theorem filled {p : Program} {e : Element} (le : Bool) (b : Block)
    (member : Family.numeric.contains e = true) (ok : admissible p.value = true)
    (size : b.size = p.size*e.bytes) :
    ∃ u, Filled p e le b u := by
  obtain ⟨t,writes,all⟩ := stores le (encoded member ok) (Nat.le_refl p.size) b.data
  refine ⟨block p.size e t,TypedRange.fill_lookup ..,rfl,?_,⟨numeric member,full p⟩,writes,?_⟩
  · rw [Region.record,size]
    have length := TypedArrays.tracking_length (i:=owner) (v:=view.view e)
      (n:=p.size*e.bytes) rfl (by change 0*e.bytes ≤ _;rw [Nat.zero_mul];exact Nat.zero_le _)
    change _ = some ((p.size*e.bytes-0*e.bytes)/e.bytes) at length
    rw [Nat.zero_mul,Nat.sub_zero,Nat.mul_div_cancel _ e.positive] at length
    exact length
  · intro i lt
    rw [all i lt,scalar,numeric member]
    rfl
end JsProof.Test262.TypedRABBackward

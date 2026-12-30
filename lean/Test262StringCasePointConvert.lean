import ObjectStringCaseLaws
import ObjectStringPosition
import ObjectStringExpression
import Test262StringPointBulkText

/-! A single code point has no cased character to its left.
Consequently, default conversion cannot select final sigma. The
input Number and the final codePointAt answer are exact, including
when the intermediate strings have length two. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringCasePoint
open Objects
open Values (Text Number)
open Strings.Casing (Direction)

open Strings.Casing (decode scan special finalSigma nearest point transform units)
open StringPointBulk (initial installed numeric converted)
open NumberOps (Exact)

theorem exact_number {n : Nat} (h : n < 0x110000) :
    Exact (.number (.ofNat n)) (Int.ofNat n) := by
  rw [Exact,NumberOps.numerator,Number.natural_exact (Nat.le_trans (Nat.le_of_lt h) (by decide))]
  rfl

theorem representable {n : Nat} (h : n < 0x110000) : Text.Representable (Text.encode n) := by
  refine ⟨Text.encode_valid h,?_⟩
  rw [Text.encode]
  split <;> simp only [List.length_cons,List.length_nil] <;> decide

theorem point_call {n : Nat} (h : n < 0x110000) :
    StringCodes.Selected initial .points initial ∧
    StringCodes.Walk StringCalls.ops .points initial [] [numeric n]
      (.text (Text.encode n),initial) :=
  ⟨installed.1,.more (converted _ _) (.encoded (exact_number h) h) (.done (representable h))⟩

theorem singleton {n : Nat} (h : n < 0x110000) : decode (Text.encode n) = [n] := by
  rw [Text.encode]
  split
  next => rfl
  next large =>
    have lo := Nat.le_of_not_lt large
    rw [decode,ite_eq_left (Text.encoded_pair lo h),Text.pairPoint,Nat.add_sub_cancel,
      Nat.add_sub_cancel,Nat.mul_comm,Nat.div_add_mod,Nat.sub_add_cancel lo]
    rfl

theorem isolated (d : Direction) (n : Nat) : point d [] n [] = d.table.read n := by
  rw [point,special,finalSigma,nearest,Bool.false_and,Bool.and_false]
  rfl

theorem converted_point {n : Nat} (h : n < 0x110000) (d : Direction) :
    transform d (Text.encode n) = units (d.table.read n) := by
  rw [transform,singleton h,scan,scan,isolated,List.append_nil]

theorem maps {d : Direction} {n m : Nat} (input : n < 0x110000) (output : m < 0x110000)
    (mapping : d.table.read n = [m]) :
    Strings.Casing.Direct d (Text.encode n) (Text.encode m) := by
  refine ⟨representable input,Strings.Casing.transform_iff.mp ?_,representable output⟩
  rw [converted_point input,mapping,units,units,List.append_nil]

theorem observed {n : Nat} (h : n < 0x110000) :
    Text.PointAt (Text.encode n) 0 n ∧
    Strings.Point.codePointAt.answer (Text.encode n) (.natural 0) = .number (.ofNat n) := by
  have hit := Text.codePointAt_encode h
  have within : 0 < (Text.encode n).length := by
    rw [Text.encode]
    split <;> simp only [List.length_cons,List.length_nil] <;> decide
  refine ⟨Text.codePointAt_iff.mp hit,?_⟩
  rw [Strings.absolute within,Strings.Point.present,hit]
  rfl

abbrev receiver (n : Nat) := Strings.Composition.text (Text.encode n)

theorem position {n : Nat} (h : n < 0x110000) {S : Type} (ops : Strings.Ops S)
    (st : Heap S) :
    Strings.Position.run (.one .codePointAt) ops st (receiver n) [numeric 0] =
      some ⟨.normal (.number (.ofNat n)),st,
        [.text (receiver n) (.normal (Text.encode n)),.number (numeric 0) (.normal .posZero)]⟩ := by
  apply (Strings.point_iff _ _ _).mpr
  exact ⟨rfl,Text.encode n,st,.posZero,Strings.Composition.as_text (representable h) ops st,
    rfl,(observed h).2.symm,rfl⟩

end JsProof.Test262.StringCasePoint

import Test262MathSqrtRead

/-!
One kernel obligation per decimal pair protects the source and verifies the proposed result by exact integer comparison. The tree composes row counts and proofs without reducing the table at its root. The caller compares the emitted source bytes against the authenticated original.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSqrt
open JsProof.Values
open Binary64 (units infinity)
open Decimal (scale significandAt significand_parity)
open JsProof.Objects
open ArrayJoin (item)
open Assign (indexKey lengthKey)

def joinText (a b : String) := a ++ ("\n" ++ b)

inductive Spells : String → Program → Prop
  | leaf : decode line = some r → Spells line [r]
  | join : Spells a xs → Spells b ys → Spells (joinText a b) (xs++ys)

theorem append_valid {xs ys : Program} (x : xs.all Row.valid = true)
    (y : ys.all Row.valid = true) : (xs++ys).all Row.valid = true := by
  induction xs with
  | nil => exact y
  | cons row rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at x
    rw [List.cons_append,List.all_cons,x.1,ih x.2]
    rfl

structure Tree where
  text : String
  rows : Program
  size : Nat
  spells : Spells text rows
  counted : rows.length = size
  all : rows.all Row.valid = true

def leaf (line : String) (row : Row) (parsed : decode line = some row)
    (ok : row.valid = true) : Tree :=
  ⟨line,[row],1,.leaf parsed,rfl,by rw [List.all_cons,ok];rfl⟩

def join (left right : Tree) : Tree :=
  ⟨joinText left.text right.text,left.rows ++ right.rows,left.size + right.size,
    .join left.spells right.spells,by rw [List.length_append,left.counted,right.counted],
    append_valid left.all right.all⟩

structure Certificate where
  leading : String
  data : Tree
  trailing : String

def Certificate.body (c : Certificate) := sourceText c.leading c.data.text c.trailing

def Certificate.valid (c : Certificate) :=
  (headerOK c.leading && headerOK c.trailing) &&
    (decide (0 < c.data.size) && decide (c.data.size ≤ Arrays.maxLength))

def Pass (strict : Bool) (source : String) :=
  ∃ header before rows after p, source = script strict (header ++ sourceText before rows after) ∧
    headerOK header = true ∧ headerOK before = true ∧ headerOK after = true ∧ Spells rows p ∧ Runs p

theorem verified (c : Certificate) {raw header : String} (bind : raw = header ++ c.body)
    (comment : headerOK header = true) (ok : c.valid = true) (strict : Bool) :
    Pass strict (script strict raw) := by
  rw [Certificate.valid,Bool.and_eq_true,Bool.and_eq_true,← c.data.counted] at ok
  exact ⟨header,c.leading,c.data.text,c.trailing,c.data.rows,congrArg (script strict) bind,
    comment,ok.1.1,ok.1.2,c.data.spells,
    approved_iff.mp ((Bool.and_eq_true _ _).mpr ⟨ok.2,c.data.all⟩)⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ header before rows after p, source = script strict (header ++ sourceText before rows after) ∧
      headerOK header = true ∧ headerOK before = true ∧ headerOK after = true ∧
      Spells rows p ∧ approved p = true := by
  obtain ⟨header,before,rows,after,p,eq,h,b,a,loop,proof⟩ := ok
  exact ⟨header,before,rows,after,p,eq,h,b,a,loop,approved_iff.mpr proof⟩

end JsProof.Test262.MathSqrt

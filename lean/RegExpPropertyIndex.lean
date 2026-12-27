import Test262UnicodeRanges

/-!
The index is an input to the Unicode property escape rules. Each leaf
binds every admitted exact spelling to the same set of code points.
Symbolic codes supplied by a reader carry no authority on their own.
-/
set_option backward.match.sparseCases false
namespace JsProof.RegExp.Property
open Test262.Unicode

structure Entry where
  names : List String
  table : Ranges

inductive Index where
  | leaf (value : Entry)
  | branch (pivot : Nat) (left right : Index)

def Index.lookup : Index → Nat → Entry
  | .leaf e, _ => e
  | .branch pivot left right, n =>
    if n < pivot then left.lookup n else right.lookup n

/-- Membership is checked as part of the source assertion, even when
    an index outside the catalogue happens to select the last entry. -/
def Denotes (index : Index) (name : String) (table : Ranges) : Prop :=
  ∃ code, name ∈ (index.lookup code).names ∧ table = (index.lookup code).table

theorem lookup_denotes {idx : Index} {i : Nat} {name : String}
    (member : name ∈ (idx.lookup i).names) : Denotes idx name (idx.lookup i).table :=
  ⟨i,member,rfl⟩

end JsProof.RegExp.Property

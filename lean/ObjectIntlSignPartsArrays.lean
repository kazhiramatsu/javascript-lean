import ObjectIntlSignLocale
import ObjectIntlRelativeArray
import ObjectIsArray

/-!
The two fresh arrays for one comparison. Give the arrays distinct
brands, keep all their part nodes on one heap and check Array.isArray
before the loop. This is a projection onto the pair under comparison.
Ordinary part records never carry either fresh array brand.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SignParts
open Relative (Memory Part build built build_preserves Built refs)
open Sign (Piece Parts)
open Arrays (Brands isArray)

def record (entry : Piece) : Part := ⟨entry.1,entry.2,none⟩

def start : Memory := ⟨[{},{prototype:=some 0}],()⟩

def first (xs : List Part) := build start xs
def final (xs : List Part) := build (first xs) xs

def left (table : Bool) (xs : List Part) :=
  if table then (first xs).nodes.length else start.nodes.length

def right (table : Bool) (xs : List Part) :=
  if table then start.nodes.length else (first xs).nodes.length

def brands (a b : ObjectId) : Brands Unit :=
  ⟨fun _ i => decide (i = a ∨ i = b),fun _ _ => .ordinary⟩

theorem ordered (a b) (h : Memory) : (brands a b).Ordered h := by
  intro i o j k _ _ proxy
  cases proxy

structure ArraysReady (h : Memory) (a b : ObjectId) (xs : List Part) : Prop where
  fresh : a ≠ b
  proto : h.node 0 = some {}
  actual : Built h a (refs (a+1) xs) xs
  expected : Built h b (refs (b+1) xs) xs
  isExpected : isArray (brands a b) h (.object b) = some (.normal true,h)
  isActual : isArray (brands a b) h (.object a) = some (.normal true,h)

theorem issued {h : Memory} {a b : ObjectId} {xs : List Part}
    (ne : a ≠ b) (parent : h.node 0 = some {})
    (actual : Built h a (refs (a+1) xs) xs)
    (expected : Built h b (refs (b+1) xs) xs) : ArraysReady h a b xs := by
  refine ⟨ne,parent,actual,expected,?_,?_⟩
  · exact (Arrays.isArray_iff (ordered a b h)).mpr
      ⟨.array expected.array (decide_eq_true (show b = a ∨ b = b from .inr rfl)),rfl⟩
  · exact (Arrays.isArray_iff (ordered a b h)).mpr
      ⟨.array actual.array (decide_eq_true (show a = a ∨ a = b from .inl rfl)),rfl⟩

theorem arrays (table : Bool) (xs : List Part) :
    ArraysReady (final xs) (left table xs) (right table xs) xs := by
  have initial := built start xs
  have next := built (first xs) xs
  have keep : Relative.preserves (first xs) (final xs) := build_preserves (first xs) xs
  have base : (first xs).node 0 = some {} := build_preserves start xs rfl
  have ne : start.nodes.length ≠ (first xs).nodes.length := Nat.ne_of_lt (Relative.separate start xs)
  cases table
  · exact issued ne (keep base) (initial.keep keep) next
  · exact issued ne.symm (keep base) next (initial.keep keep)

end JsProof.Objects.Intl.SignParts

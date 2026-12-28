import Test262ArrayAlphabetConvert

/-!
ECMA-262 (2025) §§23.1.3.30.1–2. The comparator is consistent on
this fragment, so its invocation schedule does not matter. Capture the
order and ties, including the separate undefined branch.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayAlphabet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open ArraySort (SortKey Keyer)
open ArrayFlat (Reply Reads)

open ArraySort (le direction direction_le direction_equal units lex Ordered)
open Objects.Strings (Coerced)

def Program.rank (p : Program) (v : V) : Option SortKey := do
  if v = .undef then return .undef
  let s ← p.asString v
  guard (units s)
  return direction p.descending s

inductive KeyAt (p : Program) (h : Memory) : V → SortKey → Prop where
  | missing : KeyAt p h .undef .undef
  | defined : v ≠ .undef →
      Coerced p.ops h v .string p.ops.codec.asText (.normal s,h) →
      units s = true → KeyAt p h v (direction p.descending s)

theorem keyed {p : Program} {h v k} (ready : methods h = true)
    (ok : p.rank v = some k) : KeyAt p h v k := by
  rw [Program.rank] at ok
  split at ok
  next eq => subst v; cases ok;exact .missing
  next neq =>
    obtain ⟨s,text,ok⟩ := unpack ok
    obtain ⟨_,valid,ok⟩ := unpack ok
    cases ok
    exact .defined neq (string_ok ready text) (guarded valid)

theorem undefined_last (p : Program) (s : Text) :
    le (direction p.descending s) .undef = true ∧
    le .undef (direction p.descending s) = false := ⟨rfl,rfl⟩

-- The callback returns +1 when x < y and -1 when y < x.
def callback (x y : Text) : Int := if !lex y x then 1 else if !lex x y then -1 else 0

theorem callback_order {x y} (a : units x = true) (b : units y = true) :
    le (direction true x) (direction true y) = decide (callback x y ≤ 0) := by
  rw [direction_le _ a b,callback]
  cases lex y x <;> cases lex x y <;> rfl

theorem callback_equal {x y} (a : units x = true) (b : units y = true) :
    callback x y = 0 ↔ direction true x = direction true y := by
  rw [direction_equal _ a b]
  constructor
  · intro eq
    rw [callback] at eq
    cases fwd : lex x y <;> cases rev : lex y x <;> rw [fwd,rev] at eq
    · cases eq
    · cases eq
    · cases eq
    · exact ArraySort.lex_antisymm fwd rev
  · intro same
    subst y
    have self : lex x x = true := ArraySort.reflexive (.text x)
    rw [callback,self]
    rfl

def Certified (p : Program) (h : Memory) (xs ys : List V) :=
  ∃ a b, a.map ArraySort.Entry.value = xs ∧ ArraySort.Stable a b ∧
    b.map ArraySort.Entry.value = ys ∧ ∀ x ∈ b, KeyAt p h x.value x.key

theorem certified {p : Program} {h xs ys} (ready : methods h = true)
    (done : Ordered p.rank xs ys) : Certified p h xs ys := by
  obtain ⟨a,b,seen,stable,eq⟩ := done
  have before := ArraySort.decorated seen
  refine ⟨a,b,before.1,stable,eq,?_⟩
  intro x member
  exact keyed ready (before.2.2 x (stable.1.subset member)).2
end JsProof.Test262.ArrayAlphabet

import Test262ArraySortPairCounter
import ObjectExoticPrimitive
import Test262SymbolIdentity

/-!
Represent the global numeric counter separately from the heap nodes.
The object reference occupies both slots. Conversion asks for the
well-known symbol, then calls the same toString twice in order and
carries the updated counter into the next pair.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortPair
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Id (source arrayProto root control mapFn global)
open ArrayThis.Read (eq3 returned)
open ArrayThis (checkedField checked_get methodId variableSlot)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArraySort.Abort (Allowed)
open TypedArrays.Order (Query)
open TypedArrays.Order.Abort (issue)
open ArraySort (Keyer SortKey)
open ArraySortHooks (Reads)

open Conversion (Operations)
open Conversion.Exotic (Converts)

def frame (s : Text) (b n : Nat) : Heap Nat := ⟨(Program.calls s b).start.nodes,n⟩

def effect (s : Text) : Operations Nat where
  get h i k := Objects.get (fun _ _ _ u => (.typeError,u)) h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object mapFn)
  call h fn self args := do
    guard (decide (fn = .object mapFn ∧ self = .object control ∧ args = []))
    return (.normal (.primitive (.text s)),{h with extra := bump h.extra})

def ConversionStep (s : Text) (b n : Nat) (v : V) :=
  Converts (effect s) Symbols.Constant.toPrimitive.id (frame s b n) (some .string) v
    (.normal (.primitive (.text s)),frame s b (bump n)) ∧ Bumped n (bump n)

theorem conversion (s : Text) (b : Nat) {n : Nat} (safe : n ≤ 2^53) :
    ConversionStep s b n (.object control) :=
  ⟨Conversion.Exotic.run_iff.mp rfl,bumped safe⟩

theorem reference (s : Text) (b : Nat) {x} (ok : x ∈ (Program.calls s b).items) :
    x = .object control := by
  change x ∈ [Objects.Value.object control,.object control] at ok
  cases ok with
  | head => rfl
  | tail _ last =>
    cases last with
    | head => rfl
    | tail _ none => cases none

structure Compared (s : Text) (b n : Nat) (q : Query) : Prop where
  first : ConversionStep s b n q.1
  second : ConversionStep s b (bump n) q.2
  firstKey : (Program.calls s b).keyer q.1 = some (.text s)
  secondKey : (Program.calls s b).keyer q.2 = some (.text s)
  tied : ArraySort.le (.text s) (.text s) = true

inductive Sequence (s : Text) (b : Nat) : Nat → List Query → Nat → Prop
  | nil (n : Nat) : Sequence s b n [] n
  | more : Compared s b n q → Sequence s b (bump (bump n)) qs k →
      Sequence s b n (q::qs) k

theorem trace (s : Text) (b : Nat) (qs : List Query)
    (legal : Allowed (Program.calls s b).items qs) {n : Nat} (safe : n ≤ 2^53) :
    Sequence s b n qs (count n qs.length) := by
  induction qs generalizing n with
  | nil => exact .nil n
  | cons q qs ih =>
    obtain ⟨x,y⟩ := legal q (.head _)
    have a := reference s b x
    have c := reference s b y
    refine .more ⟨?_,?_,?_,?_,ArraySort.reflexive _⟩
      (ih (fun _ mem => legal _ (.tail _ mem)) (next_safe (next_safe safe)))
    · rw [a];exact conversion s b safe
    · rw [c];exact conversion s b (next_safe safe)
    · rw [a];rfl
    · rw [c];rfl

def AllCalls (s : Text) (b : Nat) :=
  Reads (Program.calls s b).start global (key "object") (.object control) ∧
  (∃ qs, Allowed (Program.calls s b).items qs ∧ 0 < qs.length) ∧
  ∀ qs, Allowed (Program.calls s b).items qs → 0 < qs.length →
    Sequence s b 0 qs (count 0 qs.length) ∧
    (Number.ofNat (count 0 qs.length)).lt (.ofNat b) = false

theorem observed {s : Text} {b : Nat} (room : b ≤ 2) : AllCalls s b := by
  refine ⟨checked_get rfl,⟨[(.object control,.object control)],?_,by decide⟩,?_⟩
  · intro q mem
    cases mem with
    | head => exact ⟨.head _,.head _⟩
    | tail _ no => cases no
  · intro qs legal nonempty
    exact ⟨trace s b qs legal (by decide),threshold room nonempty⟩

end JsProof.Test262.ArraySortPair

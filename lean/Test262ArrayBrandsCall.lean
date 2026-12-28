import Test262ArrayBrandsSetup
import Test262ArrayPrepareCall

/-!
A single ASCII decimal digit in radix ten is exact. Other inputs to
parseInt fall outside this reader. The JSON predicate evaluates the
actual Object.prototype.toString operation, including its tag lookup.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBrands
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open IteratorCells.Id (stringProto objectCtor)
open ArrayInherited (lookup)
open ArrayCallback (Event Executes)

def asDigit : V → Option Number
  | .primitive (.text [u]) =>
    if 48 ≤ u ∧ u ≤ 57 then some (.ofNat (u-48)) else none
  | _ => none

theorem digit_iff {u : Nat} {n : Number} : asDigit (.primitive (.text [u])) = some n ↔
    ∃ k, k < 10 ∧ u = 48+k ∧ n = .ofNat k := by
  rw [asDigit]
  constructor
  · intro ok
    split at ok
    next le =>
      cases ok
      exact ⟨u-48,Nat.lt_of_le_of_lt (Nat.sub_le_sub_right le.2 48) (by decide),
        (Nat.add_sub_of_le le.1).symm,rfl⟩
    next => cases ok
  · rintro ⟨k,small,rfl,rfl⟩
    have valid : 48 ≤ 48+k ∧ 48+k ≤ 57 :=
      ⟨Nat.le_add_right 48 _,Nat.add_le_add_left (Nat.le_of_lt_succ small) 48⟩
    rw [ite_eq_left valid,Nat.add_sub_cancel_left]

def tagging : Tagging.Operations State where
  realm := IteratorCells.wrappers
  brands := ⟨fun _ i => decide (i = arrayProto),fun _ _ => .ordinary⟩
  slots _ _ := {}
  get h i k v := Objects.get IteratorCells.invoke h i k v h.nodes.length

def tag (h : Memory) (want : Text) : Option Reply := do
  guard (checkedField h objectCtor (key "prototype") (.object root))
  guard (checkedField h root (key "toString") (.object textId))
  guard (checkedField h textId (key "call") (.object callId))
  let (.normal v,t) ← Tagging.run tagging h (.object source) | none
  return (.normal (flag (GeneratorMeta.strict (.primitive (.text want)) v)),t)

def invoke (b : Predicate) (i : ObjectId) (h : Memory) (fn : Invocation) : Option Reply := do
  guard (decide (fn.callback = .object i))
  let [v,_,.object id] := fn.args | none
  guard (decide (id = source))
  match b with
  | .tag want => tag h want
  | .digit n => return (.normal (flag ((← asDigit v).gt (.ofNat n))),h)

def ops (b : Predicate) (i : ObjectId) : ArrayCallback.Ops State :=
  {IteratorCells.callback .undef with
    callable := fun _ cb => decide (cb = .object i)
    invoke := invoke b i
    allocate := ArraySpecies.create ArrayPrepare.species}

def request (m : Method) (i : ObjectId) : ArrayCallback.Request :=
  ⟨m,.object source,.object i,none⟩

variable {h : Memory} {out : Reply} {want : Text}

theorem tag_uses_symbol (ok : tag h want = some out) :
    Get IteratorCells.invoke h root (key "toString") (.object root) h.nodes.length
      (.normal (.object textId),h) ∧
    ∃ v, Tagging.Describes tagging h (.object source) (.normal v,out.2) ∧
      out.1 = .normal (flag (GeneratorMeta.strict (.primitive (.text want)) v)) := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨_,method,rest⟩ := unpack rest
  obtain ⟨_,_,rest⟩ := unpack rest
  obtain ⟨⟨status,_⟩,ran,last⟩ := unpack rest
  cases status with
  | normal =>
    cases last
    exact ⟨checked_get (guarded method),_,Tagging.sound ran,rfl⟩
  | _ => cases last

theorem digit_called {k idx i u} (ok : invoke (.digit k) i h
    ⟨.object i,.undef,[.primitive (.text [u]),idx,.object source]⟩ = some out) :
    ∃ d, d < 10 ∧ u = 48+d ∧
      out = (.normal (flag ((Number.ofNat d).gt (.ofNat k))),h) := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨_,_,rest⟩ := unpack rest
  obtain ⟨_,digit,last⟩ := unpack rest
  obtain ⟨d,small,eq,rfl⟩ := digit_iff.mp digit
  cases last
  exact ⟨_,small,eq,rfl⟩
end JsProof.Test262.ArrayBrands

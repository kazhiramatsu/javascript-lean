import Test262ArraySparseRealm

/-!
The callback observes arguments.length before any parameter write.
Only the first-level length descriptor matters for both the mapped
and unmapped arguments representations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySparse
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
open ArrayCallback.Gap (Replayed)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells (wrappers)
def arity (args : List V) : Option V :=
  match (Arguments.visible root args).own lengthKey with
  | some (.data x _ _ _) => some x
  | _ => none

theorem argument_count (args : List V) : arity args = some (num args.length) := by
  rw [arity,Arguments.initial_length]
  rfl

def answer (h : Memory) (args : List V) (n : Nat) (yes : Bool) (no : Option Bool) :
    Option Reply := do
  let actual ← arity args
  let v := if GeneratorMeta.strict actual (num n) then flag yes else no.elim .undef flag
  return (.normal v,h)

theorem answer_iff {h args n yes no z} :
    answer h args n yes no = some z ↔
      (.normal (if GeneratorMeta.strict (num (List.length args)) (num n) then flag yes
          else no.elim .undef flag),h) = z := by
  rw [answer,argument_count]
  exact Option.some.injEq .. |>.to_iff

def sameAt (h : Memory) (i k : Nat) (v : V) : Option Bool := do
  return GeneratorMeta.strict (← Indexed.read h i (indexKey k)) v

theorem read_before_compare {h i k v b} (ok : sameAt h i k v = some b) :
    ∃ x, Get IteratorCells.invoke h i (indexKey k) (.object i) h.nodes.length
      (.normal x,h) ∧ GeneratorMeta.strict x v = b := by
  obtain ⟨w,read,done⟩ := unpack ok
  exact ⟨w,Indexed.get_data read _,Option.some.inj done⟩

def examine (h : Memory) (m : Marker) (i k : Nat) (v : V) : Option Reply := do
  let t ← setValue h global calledKey (flag m.onCall)
  let same ← sameAt t i k v
  if same then return (.normal .undef,t)
  return (.normal .undef,← setValue t global matchedKey (flag m.onMiss))

theorem examined {h m i k v z} (ok : examine h m i k v = some z) :
    ∃ t x, Set IteratorCells.invoke h global calledKey (flag m.onCall)
        (.object global) h.nodes.length (.normal true,t) ∧
      Get IteratorCells.invoke t i (indexKey k) (.object i) t.nodes.length (.normal x,t) ∧
      z.1 = .normal .undef ∧
      ((GeneratorMeta.strict x v = true ∧ z.2 = t) ∨
       (GeneratorMeta.strict x v = false ∧ Set IteratorCells.invoke t global matchedKey
         (flag m.onMiss) (.object global) t.nodes.length (.normal true,z.2))) := by
  obtain ⟨t,write,rest⟩ := unpack ok
  obtain ⟨same,read,rest⟩ := unpack rest
  obtain ⟨x,found,checked⟩ := read_before_compare read
  refine ⟨t,x,assigned write,found,?_⟩
  cases same with
  | true => cases rest; exact ⟨rfl,Or.inl ⟨checked,rfl⟩⟩
  | false =>
    obtain ⟨_,written,done⟩ := unpack rest
    cases done
    exact ⟨rfl,Or.inr ⟨checked,assigned written⟩⟩
end JsProof.Test262.ArraySparse

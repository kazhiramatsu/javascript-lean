import ObjectArguments
import ObjectIteratorIndexedDrain
import Test262SymbolIdentity
import Test262TypedCtorBackedRead

/-!
A strict class constructor has an unmapped arguments object. The
single actual is forwarded by the object's intrinsic values iterator.
Collecting includes the final done check, even after the only value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorSubclass
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
def slot : Key := .symbol Symbols.Constant.iterator.id
def value (n : Nat) : V := .primitive (.number (.ofNat n))

def arguments (n : Nat) : Object :=
  (Objects.Arguments.visible 0 [value n]).put slot (.data (.object 1) true false true)

def locals (n : Nat) : Heap Unit := ⟨[{},{},arguments n],()⟩
def layout : Indexed.Layout := ⟨0,0⟩
def iter (n : Nat) := Indexed.start (locals n) 2 .value
def first (n : Nat) := Indexed.emit layout (Indexed.advance (iter n) 0) (value n) false
def done (n : Nat) := Indexed.finish layout (Indexed.stopped (first n).2)

structure Spread (n : Nat) : Prop where
  lookup : ∀ call : Calls Unit, Get call (locals n) 2 slot (.object 2) 1
    (.normal (.object 1),locals n)
  length : (arguments n).own Assign.lengthKey = some (Objects.Arguments.size 1)
  valueAt : (arguments n).own (Assign.indexKey 0) = some (.fresh (value n))
  collected : Indexed.Collected (Indexed.plain layout) (iter n) [value n] (done n).2

set_option exponentiation.threshold 4096 in
theorem spread (n : Nat) : Spread n := by
  have item : Indexed.read (locals n) 2 (Assign.indexKey 0) = some (value n) := by
    rfl
  have readLen : Indexed.read (first n).2.heap 2 Assign.lengthKey = some (value 1) := by
    rfl
  have len : Indexed.size (first n).2.heap 2 = some 1 := by
    unfold Indexed.size
    rw [readLen]
    rfl
  have initial : (Indexed.plain layout).length (iter n) 2 = some (1,iter n) := by
    have exactLength : Indexed.read (locals n) 2 Assign.lengthKey = some (value 1) := by rfl
    dsimp only [Indexed.plain,Indexed.size,iter,Indexed.start]
    rw [exactLength]
    rfl
  have cell : (Indexed.plain layout).element (Indexed.advance (iter n) 0) 2 0 =
      some (value n, Indexed.advance (iter n) 0) := by
    dsimp only [Indexed.plain,Indexed.advance,iter,Indexed.start]
    rw [item]
    rfl
  refine ⟨fun _ => get_iff.mpr rfl,rfl,rfl,?_⟩
  refine .more (j:=(first n).1) (t:=(first n).2) ?_ rfl rfl
    (.stop (j:=(done n).1) ?_ rfl)
  · exact .emit (a:=2) (len:=1) (u:=iter n) (v:=value n) (t:=Indexed.advance (iter n) 0)
      rfl initial (by decide) (Nat.zero_lt_succ _) (.value cell)
  · exact .exhausted (a:=2) (len:=1) (u:=(first n).2)
      rfl (congrArg (fun x => x.map fun i => (i,(first n).2)) len) (by decide) (Nat.le_refl _)
end JsProof.Test262.TypedCtorSubclass

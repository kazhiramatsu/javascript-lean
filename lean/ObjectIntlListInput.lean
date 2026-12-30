import ObjectIntlListDrain
import ObjectIntlTrials
import ObjectStringIteratorStart

/-!
The two built-in transformations differ in acquisition. An array
passes through @@iterator once. An already-created array iterator
also invokes the inherited identity method. Both paths start at zero
and consume the same array with the common indexed step relation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.StringList.Builtin
open Iteration
open Intl.Options (field)
open Intl.Options.Loop (array layout)
open Assignment.Closing (Hooks)
open Intl.StringList.User (text)
open Values (Text)
abbrev Memory := Heap Unit

def identity (sym : SymbolId) := ({prototype:=some 0} : Object).put
  (.symbol sym) (.data (.object 14) true false true)
def heap (sym : SymbolId) (xs : List Value) : Memory :=
  ⟨Options.realm ++ [{prototype:=some 0,properties:=[(.symbol sym,.data (.object 9) true false true)]},
    array xs,({} : Object), {prototype:=some 13,properties:=[(field "next",.data (.object 11) true false true)]},
    ({} : Object),{prototype:=some 10},identity sym,{}],()⟩

def call : Calls Unit := fun fn self args h =>
  match fn,self,args with
  | 9,.object 8,[] => (.normal (.object 12),h)
  | 14,.object 12,[] => (.normal (.object 12),h)
  | _,_,_ => (.typeError,h)

def ops : Hooks Unit := ⟨call,fun _ f => decide (f = 9 ∨ f = 11 ∨ f = 14)⟩
def record : Iteration.Record := ⟨12,.object 11⟩

def Acquired (sym : SymbolId) (xs : List Value) (receiver : ObjectId) :=
  Spread.acquire (operations ops true receiver sym) (heap sym xs) = .ready record (heap sym xs)

theorem direct (sym : SymbolId) (xs : List Value) : Acquired sym xs 8 := by
  have found : Get ops.call (heap sym xs) 8 (.symbol sym) (.object 8)
      (heap sym xs).nodes.length (.normal (.object 9),heap sym xs) := by
    exact ⟨_,.parent (o:=array xs) (j:=7) rfl (Options.Loop.own ..) rfl
      (.own (o:={prototype:=some 0,properties:=[(.symbol sym,.data (.object 9) true false true)]})
        rfl (Object.own_put ({prototype:=some 0} : Object) _ _)),.data⟩
  unfold Acquired Spread.acquire Iteration.operations
  dsimp only
  rw [Iteration.read,get_iff.mp found];rfl

theorem existing (sym : SymbolId) (xs : List Value) : Acquired sym xs 12 := by
  have found : Get ops.call (heap sym xs) 12 (.symbol sym) (.object 12)
      (heap sym xs).nodes.length (.normal (.object 14),heap sym xs) := by
    exact ⟨_,.parent (o:={prototype:=some 10}) (j:=10) rfl rfl rfl
      (.parent (j:=13) (o:={prototype:=some 13,properties:=[
        (field "next",.data (.object 11) true false true)]}) rfl rfl rfl
        (.own (o:=identity sym) rfl (Object.own_put ..))),.data⟩
  unfold Acquired Spread.acquire Iteration.operations
  dsimp only
  rw [Iteration.read,get_iff.mp found];rfl

structure Consumed (sym : SymbolId) (xs : List Value) : Prop where
  literal : Arrays.literal (some 7) (xs.map some) = some (array xs)
  regular : Acquired sym xs 8
  forwarded : Acquired sym xs 12
  items : ∃ z, Indexed.Collected (Indexed.plain layout) (Indexed.start (heap sym xs) 8 .value) xs z ∧
    z.heap.node 8 = some (array xs) ∧ z.cursor.source = none

theorem consumed (sym : SymbolId) (xs : List Value) (small : xs.length ≤ Arrays.maxLength) :
    Consumed sym xs := by
  refine ⟨(Options.Trials.materialized sym xs small).literal,direct ..,existing ..,?_⟩
  have node : (heap sym xs).node 8 = some (array xs) := rfl
  refine Indexed.Literal.suffix layout node (n:=xs.length) rfl
    (Nat.le_trans small (by decide)) (Nat.zero_add _).symm ?_
  intro i v hit
  rw [Nat.zero_add]
  have size : (xs.map some).length ≤ Arrays.maxLength := by rw [List.length_map];exact small
  obtain ⟨idx,slot⟩ := ArrayJoin.Dense.slot id hit
  change (Arrays.build _ _ (xs.map some)).own _ = _
  rw [Arrays.build_slot _ _ size (Nat.lt_of_lt_of_le idx small)]
  rw [show Arrays.slot (xs.map some) i = some v from slot];rfl

end JsProof.Objects.Intl.StringList.Builtin

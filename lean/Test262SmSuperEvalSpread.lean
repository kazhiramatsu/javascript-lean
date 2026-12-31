import Test262SmSuperEvalApply

/-!
A fresh three-element array, its iterator, and all four iterator result objects. The inherited method is captured before iteration and receives the values in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperEval
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration
open SmSuperHome (Creates creates putMethod)
open SmSuperDelete (ctor superCall method same endCheck)
open SmSuperDispatch (number)

namespace Drive
def input (a : Args) : Object :=
  (Arrays.literal (some 4) ((values a).map some)).getD { }
def extra (a : Args) : List Object :=
  [input a,SmSuperSpread.iterator,IteratorResult.object 0 (num a.a) false,
   IteratorResult.object 0 (num a.b) false,IteratorResult.object 0 (num a.c) false,
   IteratorResult.object 0 .undef true]
def world (a : Args) : Indexed.World Unit := ⟨cleared (extra a),⟨none,.value,3⟩⟩

theorem literal (a) : SmSuperSpread.Allocated (cleared []) (values a) 24 (cleared [input a]) :=
  SmSuperSpread.array_iff.mp rfl

abbrev method := Indexed.plain (S:=Unit) SmSuperSpread.layout
def state (a : Args) (xs : List Object) (i : Nat) : Indexed.World Unit :=
  ⟨cleared (input a :: SmSuperSpread.iterator :: xs),⟨some 24,.value,i⟩⟩

theorem size (a xs i) : method.length (state a xs i) 24 = some (3,state a xs i) := by
  let h := (state a xs i).heap
  have hit : Indexed.read h 24 Assign.lengthKey = some (num 3) := rfl
  have answer : Indexed.size h 24 = some 3 := by
    rw [Indexed.size,hit]
    exact congrArg some (by decide +kernel :
      ArraySearch.toLength (ArraySearch.truncate (.ofNat 3)) = 3)
  exact congrArg (fun size : Option Nat => size.map (fun n => (n,state a xs i))) answer

theorem move (a xs i) (v : V) (lt : i < 3)
    (hit : Indexed.read (state a xs i).heap 24 (Assign.indexKey i) = some v) :
    Indexed.Step method (state a xs i)
      (Indexed.emit SmSuperSpread.layout (state a xs (i+1)) v false) := by
  apply Indexed.Step.emit (a:=24) rfl (size a xs i) (by decide) lt
  apply Indexed.Selected.value
  change (Indexed.read (state a xs i).heap 24 (Assign.indexKey i)).map _ = _
  rw [hit];rfl

theorem spread (a) :
    SmSuperSpread.Spread (cleared [input a]) 24 3 (values a) (world a) := by
  let x := IteratorResult.object 0 (num a.a) false
  let y := IteratorResult.object 0 (num a.b) false
  let z := IteratorResult.object 0 (num a.c) false
  exact ⟨rfl,rfl,
    .more (move a [] 0 (num a.a) (by decide) rfl) rfl rfl
    (.more (move a [x] 1 (num a.b) (by decide) rfl) rfl rfl
    (.more (move a [x,y] 2 (num a.c) (by decide) rfl) rfl rfl
    (.stop (.exhausted rfl (size a [x,y,z] 3) (by decide) (Nat.le_refl 3)) rfl))),
    Nat.lt_succ_self 3⟩

def iterated (p : Exercise) (h : Store) (f actual : V) := do
  let (args,w) ← SmSuperSpread.spread h 24 3
  invoke p args w.heap f actual

theorem start (p : Exercise) :
    sequence p owner (iterated p) (cleared [input p.claims]) =
      some (.normal (num 0),last (extra p.claims)) := by
  apply order
  unfold iterated
  exact repack (SmSuperSpread.spread_iff.mpr (spread _)) (invokeBase p _)

structure SpreadPath (p : Exercise) : Prop where
  inputs : p.spread = p.claims
  created : SmSuperSpread.Allocated (cleared []) (values p.spread) 24 (cleared [input p.spread])
  captured : SmSuperHome.Dispatch (cleared [input p.spread]) 13 8 "method" 10 recv
  expanded : SmSuperSpread.Spread (cleared [input p.spread]) 24 3 (values p.spread) (world p.spread)
  drained : (world p.spread).cursor.source = none
  args : invoke p (values p.spread) (world p.spread).heap (.object 10) recv =
    some (.normal .undef,marked (extra p.spread))
  effects : Changed p (extra p.spread)
  result : sequence p owner (iterated p) (cleared [input p.spread]) =
    some (.normal (num 0),last (extra p.spread))

theorem direct {p : Exercise} (ok : p.spread = p.claims) : SpreadPath p := by
  refine ⟨ok,literal _,inherited _,spread _,(spread _).done,?_,changed p _,?_⟩
  · rw [ok];exact invokeBase p _
  · rw [ok];exact start p

end Drive

end JsProof.Test262.SmSuperEval

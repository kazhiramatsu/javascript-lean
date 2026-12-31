import ObjectSpreadAbort
import Test262SymbolIdentity
import ObjectIteratorIndexedDrain

/-! A closed, freshly allocated object literal contains a computed well-known key. Its method captures the iteration binding by value. The target is distinct and its call would extend the event log. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionSpreadPrimitive
open Objects
open Values (Datum Text)
abbrev V := Objects.Value

open Iteration
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason)

inductive Atom where
  | scalar (value : Datum)
  | symbol
  deriving Lean.ToExpr

def sym := Symbols.Constant.iterator.id
def Atom.value : Atom → V
  | .scalar x => .primitive x
  | .symbol => .symbol sym

theorem primitive (x : Atom) : SpreadAbort.NonObject x.value := by cases x <;> exact True.intro

structure Event where
  id : ObjectId
  self : V
  args : List V

abbrev World := Heap (List Event)

def literal : Object := {prototype:=some 0,properties:=[(.symbol sym,.fresh (.object 2))]}
def realm : World := ⟨[{},literal,{prototype:=some 0},{prototype:=some 0}],[]⟩

def record (h : World) (id : ObjectId) (self : V) (args : List V) : World :=
  {h with extra:=h.extra ++ [⟨id,self,args⟩]}

def call (v : V) : Calls (List Event) := fun id self args h =>
  (.normal (if id = 2 then v else .undef),record h id self args)

def ops (v : V) : Hooks (List Event) :=
  ⟨call v,fun _ i => decide (i = 2 ∨ i = 3)⟩

def observed := record realm 2 (.object 1) []

theorem yielded {v} (bad : SpreadAbort.NonObject v) :
    SpreadAbort.Returned (ops v) 1 sym realm realm observed 2 v :=
  ⟨get_iff.mpr rfl,rfl,rfl,bad⟩

def target (v : V) (h : World) (xs : List V) := call v 3 .undef xs h

theorem would_record (v h xs) :
    (target v h xs).2.extra = h.extra ++ [⟨3,.undef,xs⟩] := rfl

end JsProof.Test262.FunctionSpreadPrimitive

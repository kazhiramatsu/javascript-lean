import ObjectIteratorDirect
import Test262SmDelegateRead

/-!
Malformed iterator results. The projected heap retains the source, iterator, methods and the relevant inherited constructor adder. Only the iterator method and next can run. A wrong receiver or argument list would produce a distinct sentinel, never the expected TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmNonObject
open Objects
open Values (Datum)
open GeneratorMeta (V)

inductive Literal where
  | plain (x : Datum)
  | iterator
  deriving Lean.ToExpr

def Literal.value : Literal → V
  | .plain d => .primitive d
  | .iterator => .symbol 0

theorem primitive (x : Literal) (j : ObjectId) : x.value ≠ .object j := by
  cases x <;> intro bad <;> cases bad

abbrev Log := List ObjectId

def initial : Heap Log := {
  nodes := [
    {properties := [(.symbol 0,.fresh (.object 1))]}, {},
    {properties := [(Keyed.Constructor.nextKey,.fresh (.object 3))]}, {},
    {prototype := some 5},
    {properties := [(.string [97,100,100],.data (.object 6) true false true),
      (.string [115,101,116],.data (.object 6) true false true)]},{}],
  extra := []
}

def operations (x : Literal) : Assignment.Closing.Hooks Log where
  callable _ i := i == 1 || i == 3 || i == 6
  call
    | 1,.object 0,[],h => (.normal (.object 2),{h with extra := h.extra ++ [1]})
    | 3,.object 2,[],h => (.normal x.value,{h with extra := h.extra ++ [3]})
    | _,_,_,h => (.throwValue .undef,{h with extra := h.extra ++ [7]})

def afterMethod := {initial with extra := [1]}
def afterNext := {initial with extra := [1,3]}

theorem captured (x : Literal) :
    Spread.acquire (Iteration.operations (operations x) true 0 0) initial =
      .ready ⟨2,.object 3⟩ afterMethod := rfl

theorem failed_step (x : Literal) (fetch : Bool) :
    Iteration.step (operations x) fetch ⟨2,.object 3⟩ afterMethod =
      some (.failed .advance .typeError,afterNext) := by
  cases x <;> rfl

theorem spread (x : Literal) (n : Nat) :
    Spread.expand (Iteration.operations (operations x) true 0 0) initial (n+1) =
      some ⟨.abrupt .advance (some .typeError),afterNext,[]⟩ := by
  cases x <;> rfl

def context (k : Keyed.Kind) : Keyed.Constructor.Context := ⟨4,k,0⟩

theorem keyed (x : Literal) (k : Keyed.Kind) :
    Keyed.Constructor.run (context k) (operations x) 7 initial (.start (some 0)) =
      some ⟨.advance,.typeError,afterNext⟩ := by
  cases k <;> cases x <;> rfl

theorem no_call_to_adder (x : Literal) (kind : Keyed.Kind) :
    (Keyed.Constructor.run (context kind) (operations x) 7 initial (.start (some 0))).map
      (fun out => out.heap.extra) = some [1,3] := by
  rw [keyed];rfl

end JsProof.Test262.SmNonObject

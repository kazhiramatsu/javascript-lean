import ObjectIntlDateStyleColumn
import ObjectIntlDateConflictAccess
import Test262NumericText

/-!
The Own toString method wins under a string hint. An own undefined toString exposes valueOf instead. With a numeric hint, inherited Object.prototype.valueOf returns the original object before own toString. Only the correct receiver and an empty argument list authorize these calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateStyle
open Values (Text Number)
open DateConflict (txt)
open Conversion (Hint toStringKey valueOfKey)
open Digits.Access (literal peek)


inductive Event where
  | inherited | string | value
  deriving Lean.ToExpr, Repr, DecidableEq
abbrev State := List Event
abbrev Memory := Heap State

def Source.value : Source → Value
  | .missing => .undef
  | .text t => txt t
  | .number n => .primitive (.number n)
  | .method _ | .fallback _ => .object 3

def Source.returned : Source → Value
  | .method t | .fallback t => txt t
  | x => x.value

def parent : Object := {properties:=[(valueOfKey,.data (.object 4) true false true)]}
def receiver : Source → Object
  | .method _ => {prototype:=some 2,properties:=[(toStringKey,.fresh (.object 5))]}
  | .fallback _ => {prototype:=some 2,properties:=[(valueOfKey,.fresh (.object 6)),
      (toStringKey,.fresh .undef)]}
  | _ => {}
def bag (k : Field) (x : Source) := literal [(k.key,x.value)]
def memory (k : Field) (x : Source) (events : State := []) : Memory :=
  ⟨[{},bag k x,parent,receiver x,{},{},{}],events⟩
def reject : Calls State := fun _ _ _ h => (.typeError,h)
def emit (h : Memory) (e : Event) := { h with extra := h.extra ++ [e] }
def operations (x : Source) : Conversion.Operations State where
  get h i k := get reject h i k (.object i) 2
  callable _ v := match v with
    | .object 4 | .object 5 | .object 6 => true
    | _ => false
  call h f self args := match f,self,args with
    | .object 4,.object 3,[] => some (.normal self,emit h .inherited)
    | .object 5,.object 3,[] => some (.normal x.returned,emit h .string)
    | .object 6,.object 3,[] => some (.normal x.returned,emit h .value)
    | _,_,_ => none

def codec : Strings.Codec := ⟨fun _ => none,fun _ => none,JsProof.Test262.NumericText.toNumber⟩
def ops (id : SymbolId) (x : Source) : Strings.Ops State :=
  ⟨codec,operations x,id,fun _ _ => none⟩

def calls : Source → Hint → State
  | .method _,.number => [.inherited,.string]
  | .method _,.string => [.string]
  | .fallback _,_ => [.value]
  | _,_ => []

theorem primitive (k : Field) (x : Source) (id : SymbolId) (hint : Hint) :
    Conversion.Exotic.Converts (operations x) id (memory k x) (some hint) x.value
      (.normal x.returned,memory k x (calls x hint)) := by
  apply Conversion.Exotic.run_iff.mp
  cases x <;> cases hint <;> rfl

theorem slot (k : Field) (x : Source) : peek (bag k x) k.key = x.value := by
  have own : (bag k x).own (Options.field k.key) = some (.fresh x.value) := Object.own_put ..
  rw [peek,own];rfl

end JsProof.Objects.Intl.DateStyle

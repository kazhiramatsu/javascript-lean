import Test262FunctionApplyVectorsReject
import ObjectExoticPrimitive

/-! The numeric conversion first checks @@toPrimitive. A call returning an object leaves its assignment visible to toString, with the original object as receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionApplyVectors
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)

open FunctionThis (Family)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Assign (indexKey lengthKey)
open FunctionDispatch.Effects (PrefixReads Measured Collected provide collected_iff)
open ArgumentScripts (withMethods calleeKey)
open FunctionCallVectors (same)
open FunctionDispatch.Effects (applyWith returned_iff Failed failed_iff)

structure Second where
  first : Text
  test : Text
  yes : Text
  no : Text
  deriving Repr, Lean.ToExpr

structure Hooks where
  value : V
  second : Option Second
  expected : V
  number : Nat
  deriving Repr, Lean.ToExpr

def setAnswer (h : World) (v : V) : World := {h with extra := {h.extra with answer := v}}

def boxMethod (q : Hooks) : Conversion.Operations State where
  get := basic.get
  callable _ fn := match fn with
    | .object 6 | .object 7 => true
    | _ => false
  call h fn self args := do
    let (.object 5,[]) := (self,args) | none
    match fn,q.second with
    | .object 6,none => return (.normal (num q.number),setAnswer h q.value)
    | .object 6,some c => return (.normal (.object 8),setAnswer h (.primitive (.text c.first)))
    | .object 7,some c =>
      let eq := same h.extra.answer (.primitive (.text c.test))
      return (.normal (num q.number),setAnswer h (.primitive (.text (if eq then c.yes else c.no))))
    | _,_ => none

def boxObject (q : Hooks) : Object :=
  {node with properties := [(Conversion.valueOfKey,.fresh (.object 6))] ++
    (if q.second.isSome then [(Conversion.toStringKey,.fresh (.object 7))] else [])}

def start (q : Hooks) : World :=
  initial {node with properties := [(lengthKey,.fresh inputId)]}
    {answer := if q.second.isSome then q.value else flag false} (boxObject q)

def convert (q : Hooks) (h : World) (x : V) : Option (Outcome State ArraySearch.Offset) := do
  let (.normal v,s) ← Conversion.Exotic.run (boxMethod q) 1 h (some .number) x | none
  numeric s v

def convertedOps (q : Hooks) : ArraySearch.Ops State :=
  ArraySearch.ordinary inert (fun _ _ => none) (convert q)

theorem length_input (q : Hooks) :
    (convertedOps q).get (start q) 4 lengthKey = some (.normal inputId,start q) := by rfl'

theorem conversion {q h x n u} (ok : convert q h x = some (.normal n,u)) :
    ∃ v, Conversion.Exotic.Converts (boxMethod q) 1 h (some .number) x (.normal v,u) ∧
      numeric u v = some (.normal n,u) := by
  obtain ⟨⟨r,t⟩,step,cont⟩ := Assign.bind_some_iff.mp ok
  cases r with
  | normal v =>
    change numeric t v = _ at cont
    have sameState : t = u := by
      cases v with
      | primitive d => cases d <;> cases cont; rfl
      | _ => cases cont
    cases sameState
    exact ⟨v,Conversion.Exotic.run_iff.mp step,cont⟩
  | _ => cases cont

end JsProof.Test262.FunctionApplyVectors

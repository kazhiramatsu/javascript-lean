import Test262ArgumentOwnAttributesOrigin
import ObjectArraySortDecorate
import ObjectArraySearchProbe
import ObjectEnumerateMembership
import NumberOrder

/-! The observable projection of a fresh dense GetOwnPropertyNames result after an ordinary default sort. A symbol does not participate. The only search is indexOf from zero. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentOwnAttributes
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)

def sortKey : ArraySort.Keyer
  | .primitive (.text s) => some (.text s)
  | _ => none

def allNames (o : Object) := o.ownKeys.filterMap Enumerate.onlyNames

def listNames (m : ArgumentScripts.Frame) : Option (List V) := do
  let o ← (store m).node m.id
  ArraySort.sorted sortKey (allNames o)

def Enumerated (m : ArgumentScripts.Frame) (vs : List V) :=
  ∃ o, (store m).node m.id = some o ∧ ArraySort.Ordered sortKey (allNames o) vs ∧
    ∀ f call box, Enumerate.run (Enumerate.ordinary f call box) (store m) .names (.object m.id) =
      Enumerate.observed (store m) f (allNames o) [.effect (.keys m.id (.normal o.ownKeys))]

theorem enumeration {m vs} (ok : listNames m = some vs) : Enumerated m vs := by
  obtain ⟨o,node,done⟩ := Assign.bind_some_iff.mp ok
  exact ⟨o,node,ArraySort.sorted_iff.mp done,fun _ _ _ => Enumerate.names node⟩

def index (needle : V) : Nat → List V → Option Nat
  | _,[] => none
  | i,v::vs => if ArraySearch.equal .indexOf needle v then some i else index needle (i+1) vs

inductive First (needle : V) : Nat → List V → Option Nat → Prop
  | miss (i) : First needle i [] none
  | found {i v vs} : ArraySearch.equal .indexOf needle v = true → First needle i (v::vs) (some i)
  | next {i v vs k} : ArraySearch.equal .indexOf needle v = false → First needle (i+1) vs k →
      First needle i (v::vs) k

theorem first (needle : V) (i : Nat) (vs : List V) : First needle i vs (index needle i vs) := by
  induction vs generalizing i with
  | nil => exact .miss i
  | cons v vs ih =>
    rw [index]
    cases h : ArraySearch.equal .indexOf needle v with
    | false => exact .next h (ih _)
    | true => exact .found h

def nonnegative : V → Bool
  | .primitive (.number n) => n.ge .posZero
  | _ => false

theorem sign (k : Option Nat) : nonnegative (ArraySearch.answer .indexOf k) = k.isSome := by
  cases k with
  | none => rfl
  | some i => exact Values.Number.natural_nonnegative i

structure Probe where
  name : Text
  present : Bool
  deriving Lean.ToExpr

def probe (vs : List V) (p : Probe) : Bool :=
  decide ((index (.primitive (.text p.name)) 0 vs).isSome = p.present)

theorem probed {vs p} (ok : probe vs p = true) :
    ∃ k, First (.primitive (.text p.name)) 0 vs k ∧
      nonnegative (ArraySearch.answer .indexOf k) = p.present :=
  ⟨_,first _ _ _,(sign _).trans (of_decide_eq_true ok)⟩

end JsProof.Test262.ArgumentOwnAttributes

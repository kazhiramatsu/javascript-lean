import ObjectIteratorDenseList
import Test262FunctionReturnFrame
import Test262VariableGlobalStore
import Test262CompoundNumbers
import Test262FunctionNewRead
import Test262ValueChoiceRead
import Test262WriteSyntax

/-!
ECMA-262 (2025) §§10.4.2, 13.2 and 15.3. Build arrays for rest parameters
and returned pairs. The projected heap tracks Object.prototype, Function.prototype and
Array.prototype at 0, 1 and 4. Only keys read by the admitted programs are observed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowBindings
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open FunctionReturn (Env fetch initializeNames)
open Objects.Iteration

abbrev Store := Heap Unit
abbrev Mode := Destructuring.Write.Modes

def arrayProto : ObjectId := 4
def initial : Store :=
  (FunctionNew.start.allocate (Objects.Arrays.build (some 0) 0 [])).2

/-- No array assignment or inherited setter is used for CreateDataProperty. -/
def array (h : Store) (xs : List V) : Option (ObjectId × Store) := do
  guard (xs.length ≤ Objects.Arrays.maxLength)
  let (i,t) := Dense.fresh h (some arrayProto)
  let u ← Append.go i t 0 xs
  pure (i,u)

structure ArrayResult (h : Store) (xs : List V) (i : ObjectId) (u : Store) : Prop where
  bounded : xs.length ≤ Objects.Arrays.maxLength
  fresh : i = (Dense.fresh h (some arrayProto)).1
  materialized : ∃ t, Dense.Result h (some arrayProto) xs u t

theorem array_iff {h xs i u} : array h xs = some (i,u) ↔ ArrayResult h xs i u := by
  constructor
  · intro ok
    obtain ⟨_,room,run⟩ := unpack ok
    have enough := allowed room
    obtain ⟨v,t,done⟩ := Dense.materialize h (some arrayProto) (xs := xs) enough
    obtain ⟨w,writes,endpt⟩ := unpack run
    cases Option.some.inj (done.writes.symm.trans writes)
    cases Option.some.inj endpt
    exact ⟨enough,rfl,t,done⟩
  · rintro ⟨bound,rfl,t,created⟩
    exact repack (permit bound) (repack created.writes rfl)

theorem array_shape {h xs i u} (made : array h xs = some (i,u)) :
    h.node i = none ∧ ∃ t, u.node i = some t ∧
      Objects.Arrays.lengthOf t = some (xs.length,true) ∧
      ∀ n, n < Objects.Arrays.maxLength →
        t.own (Objects.Assign.indexKey n) = (Dense.lookup xs n).map Descriptor.fresh := by
  obtain ⟨_,rfl,t,ready⟩ := array_iff.mp made
  exact ⟨ready.newId,t,ready.done,ready.length,ready.cell⟩

/-- This fragment only projects from ordinary data objects created locally.
The result is unavailable for a primitive receiver or an abrupt result. -/
def property (h : Store) (v : V) (k : Key) : Option V := do
  let .object i := v | none
  let (.normal x,_) ← Objects.get FunctionNew.deny h i k v h.nodes.length | none
  pure x

theorem property_iff {h i k v} : property h (.object i) k = some v ↔
    ∃ t, Objects.Get FunctionNew.deny h i k (.object i) h.nodes.length (.normal v,t) := by
  constructor
  · intro ok
    obtain ⟨⟨c,t⟩,read,result⟩ := unpack ok
    cases c with
    | normal x =>
      cases Option.some.inj result
      exact ⟨t,Objects.get_iff.mpr read⟩
    | _ => cases result
  · rintro ⟨t,read⟩
    exact repack (Objects.get_iff.mp read) rfl

theorem property_observed {h i k v} (read : property h (.object i) k = some v) :
    Objects.Get FunctionNew.deny h i k (.object i) h.nodes.length (.normal v,h) := by
  obtain ⟨t,step⟩ := property_iff.mp read
  have kept : t = h := by
    obtain ⟨_,_,hit⟩ := step
    generalize _root_.Option.map _ _ = d at hit
    cases hit <;> rfl
  exact kept ▸ step

def record (h : Store) (pairs : List (Key × V)) : ObjectId × Store :=
  h.allocate { prototype := some 0, properties := pairs.map fun p => (p.1,.fresh p.2) }

theorem record_cell (h : Store) (k : Key) (v : V) :
    let (id,u) := record h [(k,v)]
    h.node id = none ∧ ∃ o, u.node id = some o ∧ o.own k = some (.fresh v) := by
  let o : Object := {prototype := some 0, properties := [(k,.fresh v)]}
  refine ⟨h.allocate_fresh o,o,h.node_allocate o,?_⟩
  change (if k = k then some (Descriptor.fresh v) else none) = some _
  exact ite_eq_left rfl

end JsProof.Test262.ArrowBindings

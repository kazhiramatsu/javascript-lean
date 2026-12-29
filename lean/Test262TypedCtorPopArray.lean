import Test262TypedCtorPopRead
import Test262TypedCtorObject
import ObjectArrayEnds
import ObjectDelete

/-!
An ordinary array pop is a direct indexed read, deletion and
ArraySetLength, including the final empty pop that sets length to
zero. Only ordinary transparent object reads and numeric lengths are
admitted. ArrayEnds.prepare captures the pre-mutation length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorPop
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Static (End)
open TypedArrays.ObjectInput (Constructs evaluate Compatible)
open TypedArrayFamily (Factory Family Features Visits)
open TypedArrays.Species (number)
open TypedCtorObject (State Memory Event emit answer unsupported small)
open TypedStaticGate (iteratorKey ordinary)
open TypedStaticGate.Id (typed customProto src iter openIt next root arrayProto)
open TypedInput (request)
open TypedInputCells (Place)
open TypedStaticStore (Committed commit)
open TypedColumn (normalize)
open ByteConversions (Column atIndex)
open Assign (lengthKey indexKey)
open IteratorPlan (staticRead static_get)

def values := TypedStaticGate.Id.list
def popFn := TypedStaticGate.Id.ctor

def base : ArraySearch.Ops State :=
  ArraySearch.ordinary ArraySize.inert (fun _ _ => none) (fun h v => do
    let .primitive (.number n) := v | none
    return (.normal (ArraySearch.truncate n),h))

def put (h : Memory) (i : Nat) (k : Key) (v : V) : Option (Outcome State Unit) := do
  guard (k = lengthKey)
  let (.normal true,t) ← Arrays.SetLength.set (ArraySize.methods TypedStaticGate.Id.errorProto) i v h
    | none
  return (.normal (),t)

def erase (h : Memory) (i : Nat) (k : Key) : Option (Outcome State Unit) := do
  let (.normal true,t) ← Deletion.remove h i k | none
  return (.normal (),t)

def action : ArrayEdit.Ops State where
  base := base
  allocate _ _ _ := none
  create _ _ _ _ := none
  put := put
  erase := erase

def pop (h : Memory) : Option (V × Memory) := do
  let (.normal plan,t) ← ArrayEnds.prepare action h .pop (.object values) [] | none
  let ⟨.normal (),g,_⟩ ← ArrayEdit.perform action t plan.script | none
  return (plan.answer,g)

theorem deleted {h i k r t} (ok : erase h i k = some (r,t)) :
    Deletion.Removed h i k (.normal true,t) := by
  obtain ⟨⟨x,_⟩,removed,done⟩ := unpack ok
  cases x with
  | normal v => cases v <;> cases done;exact Deletion.remove_iff.mp removed
  | _ => cases done

theorem resized {h i v r t} (ok : put h i lengthKey v = some (r,t)) :
    Arrays.SetLength.Sets (ArraySize.methods TypedStaticGate.Id.errorProto) i v h
      (.normal true,t) := by
  obtain ⟨_,_,rest⟩ := unpack ok
  obtain ⟨⟨x,_⟩,step,done⟩ := unpack rest
  cases x with
  | normal v => cases v <;> cases done;exact Arrays.SetLength.set_iff.mp step
  | _ => cases done

theorem popped {h g v} (ok : pop h = some (v,g)) :
    ∃ plan t actions, ArrayEnds.prepare action h .pop (.object values) [] =
        some (.normal plan,t) ∧
      ArrayEdit.Steps action t plan.script ⟨.normal (),g,actions⟩ ∧ plan.answer = v := by
  obtain ⟨⟨r,t⟩,ready,rest⟩ := unpack ok
  cases r with
  | normal plan =>
    obtain ⟨⟨out,_,jobs⟩,edited,last⟩ := unpack rest
    cases out with
    | normal u =>
      cases u
      cases last
      exact ⟨plan,t,jobs,ready,ArrayEdit.perform_iff.mp edited,rfl⟩
    | _ => cases last
  | _ => cases rest
end JsProof.Test262.TypedCtorPop

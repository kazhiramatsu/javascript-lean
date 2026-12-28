import Test262TypedSpecies

/-!
The destination projection describes the internal slots visible to
ValidateTypedArray immediately after a constructor's normal return.
The native one-size overload allocates a fresh buffer. A full subarray
shares the source buffer and inherits length tracking when present.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesDefault
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrays.Species (Arguments Produced)
open TypedArrayStates (Layout)
open TypedArrayFamily (Family)
open TypedCallback (Parts compatible)
open TypedCallback.Read (nat create)
open SpeciesConstructor (ctorKey Selected)
open TypedArrays (Witness)
open TypedSpecies (Input Memory Edit Site Failure Changed Began Complete request kept
  sourceBuffer outputBuffer resultId original selection initial)
open TypedSpecies.Read (ctor box species define input literal endAll endPass)
open TypedArrays.Species (Sufficient)

def expose (r : Witness) (id : Nat) : Option TypedArrays.View :=
  if id = r.id then some r.view else none

def returned (ctor : Nat) (args : Arguments) (r : Witness) (effect : Memory → Memory) :
    TypedArrays.Species.Ops TypedSpecies.State where
  select := selection
  construct := fun id actual h =>
    if id = ctor ∧ actual = args then some (.normal (.object r.id),effect h) else none
  slots := fun _ => expose r
  load := fun _ _ => r.capacity

theorem valid_result {r : Witness} (size : r.length = some amount) :
    TypedArrays.validate (expose r) (fun _ => r.capacity) (.object r.id) = .normal r := by
  have own : expose r r.id = some r.view := by rw [expose,ite_eq_left rfl]
  have ok : r.outOfBounds = false := by
    cases status : r.outOfBounds with
    | false => rfl
    | true =>
      rw [(TypedArrays.out_of_bounds status).1] at size
      cases size
  rw [TypedArrays.read_present own]
  have same : TypedArrays.witness (fun _ => r.capacity) r.id r.view = r := rfl
  rw [same,ok]
  rfl

theorem produced {src dst : Witness} {args : Arguments} {ctor : Nat} {h t : Memory}
    (choice : Selected selection h src.id (.normal ctor,t))
    (enough : Sufficient src.view.element args dst) (effect : Memory → Memory) :
    Produced (returned ctor args dst effect) src args h (.normal dst,effect t) := by
  obtain ⟨_,present,_⟩ := enough.length
  refine .normal choice (.normal (a:=.object dst.id) (t:=effect t) ?_ ?_)
  · change (if ctor = ctor ∧ args = args then _ else _) = _
    rw [ite_eq_left ⟨rfl,rfl⟩]
  · exact Prod.ext (TypedArrays.Species.validated.mpr ⟨valid_result present,enough⟩) rfl

def fresh (k : Element) (n : Nat) : Witness :=
  ⟨resultId,⟨k,outputBuffer,0,some n⟩,.live (n*k.bytes)⟩

theorem fresh_length (k : Element) (n : Nat) : (fresh k n).length = some n := by
  have fits : (fresh k n).view.Fits (n*k.bytes) :=
    (TypedArrays.fixed_iff (count:=n) rfl).mpr (Nat.le_of_eq (Nat.zero_add _))
  exact TypedArrays.live_length (i:=resultId) fits

def native (src : Witness) : Arguments → Witness
  | .size n => fresh src.view.element n
  | .region .. => {src with id:=resultId}

inductive Native (src : Witness) : Arguments → Witness → Prop where
  | size : Native src (.size n) (fresh src.view.element n)
  | share : src.view.offset = 0 →
      Native src (.region src.view.buffer 0 src.view.fixed) {src with id:=resultId}

variable {a : Input} {k : Element} {f : Factory} {le : Bool} {mem : DataViews.Bytes}
    {op : TypedSpecies.Op} {args : Arguments}

theorem native_shape (start : Began a k f le mem op args) :
    Native (original a k f) args (native (original a k f) args) := by
  cases start with
  | subarray => exact .share rfl
  | _ => exact .size

theorem enough (ready : Prepared a.sample k f le mem)
    (start : Began a k f le mem op args) :
    Sufficient (original a k f).view.element args (native (original a k f) args) := by
  cases start with
  | subarray => exact ⟨⟨_,TypedSpecies.length ready,Nat.zero_le _⟩,rfl⟩
  | _ => exact ⟨⟨_,fresh_length _ _,Nat.le_refl _⟩,rfl⟩

theorem distinct (a : Input) (k : Element) (f : Factory) (n : Nat) :
    (original a k f).id ≠ (fresh k n).id ∧
    (original a k f).view.buffer ≠ (fresh k n).view.buffer :=
  ⟨show 0 ≠ 10 by decide,show 11 ≠ 13 by decide⟩
end JsProof.Test262.TypedSpeciesDefault

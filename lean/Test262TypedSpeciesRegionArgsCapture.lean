import Test262TypedSpeciesRegionArgsView
import ObjectArguments
import ObjectBounds
import ObjectIteratorIndexedData

/-!
Construct the ordinary species closure's receiver from its prototype
before returning a different object. For these distinct simple formal
names the mapped and unmapped arguments objects have the same visible
indices. There is no write to the parameters or to arguments.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesRegionArgs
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
open TypedSpecies (customId symbol)
open TypedArraySetup (tracks)
open TypedArrays.Species (number)

open Iteration

def protoId := 16
def receiverId := 17
def base : Memory :=
  initial.setNode customId
    {properties:=[(key "prototype",.data (.object protoId) true false false)]}

def holder : Memory :=
  (TypedSpecies.applyEdit base (.write .own (.object 3))).getD base

def stored : Memory :=
  (TypedSpecies.applyEdit holder (.write .species (.object customId))).getD holder

def allocate (h : Memory) : Memory := (h.allocate {prototype:=some protoId}).2

def capture (args : List V) (h : Memory) : Memory :=
  {allocate h with extra:={h.extra with
    calls:=h.extra.calls ++ [⟨customId,.object receiverId,args⟩]}}

def Lookup (h : Memory) (id : Nat) (prop : Key) (v : V) :=
  ∀ call : Calls TypedSpecies.State, Get call h id prop (.object id) h.nodes.length (.normal v,h)

structure Installed : Prop where
  assigned : Changed base (.write .own (.object 3)) holder
  registered : Changed holder (.write .species (.object customId)) stored
  chosen : Selected selection stored 0 (.normal customId,stored)
  prototype : Lookup stored customId (key "prototype") (.object protoId)
  fresh : stored.node receiverId = none
  identity : (stored.allocate {prototype:=some protoId}).1 = receiverId

theorem installed : Installed :=
  ⟨TypedSpecies.changed rfl,TypedSpecies.changed rfl,SpeciesConstructor.run_iff.mp rfl,
   Indexed.get_data rfl,rfl,rfl⟩

structure Instance (h : Memory) : Prop where
  holderRead : Lookup h 0 ctorKey (.object 3)
  speciesRead : Lookup h 3 symbol (.object customId)
  prototypeRead : Lookup h customId (key "prototype") (.object protoId)
  instanceOf : Reach h receiverId protoId
  override : receiverId ≠ resultId

theorem instance_of (args : List V) : Instance (capture args stored) :=
  ⟨Indexed.get_data rfl,Indexed.get_data rfl,Indexed.get_data rfl,
    .edge (n:={prototype:=some protoId}) rfl rfl,by decide⟩

/-- The counterfactual pads a missing third argument with undefined.
It makes no claim about how any engine implements the call internally. -/
def observed (extra : Bool) (args : Arguments) : List V :=
  match args with
  | .region _ _ none => if extra then args.values ++ [.undef] else args.values
  | _ => args.values

theorem standard (args : Arguments) : observed false args = args.values := by
  cases args with
  | size => rfl
  | region _ _ len => cases len <;> rfl

def formal (xs : List V) (i : Nat) := (Objects.Arguments.atIndex xs i).getD .undef

structure Forwarded (k : Element) (auto : Bool) (n : Nat) (xs : List V) : Prop where
  buffer : formal xs 0 = .object sourceBuffer
  offset : formal xs 1 = number k.bytes
  length : formal xs 2 = if auto then .undef else number n
  actualLength : ∀ p, (Objects.Arguments.visible p xs).own Assign.lengthKey =
    some (Objects.Arguments.size xs.length)
  actualIndices : ∀ p i, i < Arrays.maxLength →
    (Objects.Arguments.visible p xs).own (Assign.indexKey i) =
      (Objects.Arguments.atIndex xs i).map Descriptor.fresh

theorem forwarded (k : Element) (auto : Bool) (n : Nat) (extra : Bool) :
    Forwarded k auto n (observed extra (selected k auto n)) := by
  have bound : (observed extra (selected k auto n)).length ≤ Arrays.maxLength := by
    cases auto <;> cases extra <;> first | exact (by decide : 3 ≤ Arrays.maxLength) | exact (by decide : 2 ≤ Arrays.maxLength)
  refine ⟨?_,?_,?_,fun p => Objects.Arguments.initial_length p _,
    fun p i lt => Objects.Arguments.initial_index p _ i bound lt⟩
  · cases auto <;> cases extra <;> rfl
  · cases auto <;> cases extra <;> rfl
  · cases auto <;> cases extra <;> rfl

def Created (a : Input) (k : Element) (f : Factory) (n : Nat) (extra : Bool) : Prop :=
  let args := selected k (tracks f) n
  let output := sliced k (tracks f) n
  let xs := observed extra args
  let t := capture xs stored
  Forwarded k (tracks f) n xs ∧
  Produced (TypedSpeciesDefault.returned customId args output (capture xs))
    (original a k f) args stored (.normal output,t) ∧
  t.extra.calls = [⟨customId,.object receiverId,xs⟩] ∧ Instance t

theorem created (a : Input) (k : Element) (f : Factory) (n : Nat) (extra : Bool) :
    Created a k f n extra :=
  ⟨forwarded ..,TypedSpeciesDefault.produced (src:=original a k f)
    (args:=selected k (tracks f) n) (dst:=sliced k (tracks f) n) installed.chosen
    ⟨⟨n,sliced_length ..,Nat.zero_le _⟩,rfl⟩ _,rfl,instance_of _⟩
end JsProof.Test262.TypedSpeciesRegionArgs

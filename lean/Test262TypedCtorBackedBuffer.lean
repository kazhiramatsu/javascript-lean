import Test262TypedCtorBackedView

/-!
A compact graph for ArrayBuffer object identities. Source block 0
can have the SharedArrayBuffer prototype or a derived prototype. A
fresh target inherits from intrinsic ArrayBuffer.prototype in either
case, even with a throwing accessor on the source constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorBacked
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Factory Features Visits)
open TypedArrayStates (targetId bufferId)
open TypedArrays.Construction (Geometry Initialized)
open TypedArrays.Species (big)
open TypedArrays.Copy (geometry target)
open TypedCtorCopy (destination)

namespace Buffer
open TypedCtorNew (World)
open TypedCtorCopy (buffer makeBuffer)
open SpeciesConstructor (ctorKey)
open ConstructorRealm (protoKey)

def sourceProto (shared : Bool) : Object :=
  {prototype:=some (if shared then 2 else 1),
   properties:=[(ctorKey,.data (.object 6) true false true)]}

def sourceClass (shared : Bool) : Object :=
  {prototype:=(if shared then none else some 4),
   properties:=[(protoKey,.data (.object 5) false false false),
    (TypedSpecies.symbol,.accessor (some 7) none false true)]}

def intrinsic : Object := {properties:=[(protoKey,.data (.object 1) false false false)]}
def abProto : Object :=
  {prototype:=some 2,properties:=[(ctorKey,.data (.object 4) true false true)]}
def objectProto : Object :=
  {properties:=[(Prototypes.legacyKey,.accessor (some 3) (some 8) false true)]}

def before (shared : Bool) : World :=
  ⟨[{prototype:=some 5},abProto,objectProto,{},intrinsic,sourceProto shared,sourceClass shared,
    {},{},{}],()⟩

def id := 10
def after (shared : Bool) := ((before shared).allocate buffer).2

def calls (shared : Bool) : Calls Unit := fun fn self args h =>
  match fn,self,args with
  | 3,.object i,[] => (Lineage.direct h i).getD (.typeError,h)
  | 7,.object 6,[] =>
    if shared then (.normal self,h) else (.throwValue (.object 9),h)
  | _,_,_ => (.typeError,h)

def lookup (shared : Bool) : ConstructorRealm.Ops Unit :=
  ⟨calls shared,fun _ => none,3⟩

def sourceSpecies (shared : Bool) : SpeciesConstructor.Ops Unit :=
  ⟨4,2,calls shared,3,fun _ i => decide (i = 4 ∨ i = 6)⟩

structure Observed (shared : Bool) (w : Witness) (d : Element) : Prop where
  -- The constructor is selected intrinsically. Its prototype is read.
  constructor : ConstructorRealm.Read (lookup shared) 4 (fun _ => 1) (before shared)
    (.normal 1,before shared)
  allocated : makeBuffer w d (before shared) = some (id,after shared)
  fresh : (before shared).node id = none ∧ (after shared).node id = some buffer
  retained : (before shared).node 0 = (after shared).node 0 ∧ id ≠ 0
  -- Only the subclass case observes the first two reads.
  prototype : Get (calls shared) (after shared) id Prototypes.legacyKey (.object id) 3
    (.normal (.object 1),after shared)
  ordinary : Get (calls shared) (after shared) 4 protoKey (.object 4) 1
    (.normal (.object 1),after shared)
  property : Get (calls shared) (after shared) id ctorKey (.object id) 2
    (.normal (.object 4),after shared)
  other : Get (calls shared) (after shared) 0 ctorKey (.object 0) 2
    (.normal (.object 6),after shared)

theorem observed {w d n} (ok : Initialized d (.copy w) (geometry n)) (shared : Bool) :
    Observed shared w d :=
  ⟨ConstructorRealm.read_iff.mp rfl,TypedCtorCopy.independent ok _,⟨rfl,rfl⟩,
   ⟨rfl,by decide⟩,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

theorem no_species : SpeciesConstructor.Selected (sourceSpecies false) (before false) 0
    (.throwValue (.object 9),before false) := SpeciesConstructor.run_iff.mp rfl

theorem distinct {shared w d} (visible : Observed shared w d) :
    ¬ Get (calls shared) (after shared) id ctorKey (.object id) 2
        (.normal (.object 6),after shared) := by
  intro wrong
  cases (get_iff.mp visible.property).symm.trans (get_iff.mp wrong)

end Buffer
end JsProof.Test262.TypedCtorBacked

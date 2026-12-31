import Test262SmTypedCloneBuffer

/-!
A control SpeciesConstructor call would throw the literal getter error both before and after the whole batch. The typed copy constructor instead uses its internal slot algorithm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedClone
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V key str flag num unpack repack guarded ascii)
open TypedArrays (Witness Element)
open TypedArrays.Species (big)
open TypedArrays.Construction (Initialized)
open TypedArrays.Copy (Path geometry target)
open TypedArrays.Transfer (Copied lane)
open TypedCtorCopy (destination readAt Converted)
open TypedArrayIndex (Filled region converted exactCell Snapshot)
open TypedArrayResize (format)
open ByteConversions (atIndex)
open DataViews (Bytes)
open SmTypedShell (Ctor roster Group)
open FunctionNew (Store deny)


open SpeciesConstructor (ctorKey)
open TypedCtorCopy (buffer base)
open GeneratorMeta (hidden fn)

-- The throwing own species accessor is enumerable and configurable,
-- as specified for object literal accessors. This ordinary object replaces
-- the inherited writable constructor on the donor buffer.
def trap : Objects.Object :=
  {prototype:=some 3,properties:=[(TypedSpecies.symbol,.accessor (some 5) none true true)]}
def setup : Store :=
  ⟨[buffer,base,trap,{},fn 3 "ArrayBuffer" 1,fn 3 "get [Symbol.species]" 0,{}],()⟩
def poisoned := buffer.put ctorKey (.fresh (.object 2))
def installed := setup.setNode 0 poisoned

def thrown (message : Text) : Objects.Object :=
  {prototype:=some 6,properties:=[hidden "message" (.primitive (.text message)) true]}

def failIfRead (message : Text) : Calls Unit := fun getter receiver args h =>
  if getter = 5 ∧ receiver = .object 2 ∧ args = [] then
    let (i,t) := h.allocate (thrown message)
    (.throwValue (.object i),t)
  else (.typeError,h)

def spec (message : Text) : SpeciesConstructor.Ops Unit :=
  ⟨4,2,failIfRead message,2,fun _ i => decide (i = 4)⟩

def Hot (h : Store) := h.node 0 = some poisoned ∧ h.node 2 = some trap

theorem setup_exact :
    (∀ call : Calls Unit, set call setup 0 ctorKey (.object 2) (.object 0) 2 =
      some (.normal true,installed)) ∧ Here installed ∧ Hot installed :=
  ⟨fun _ => rfl,rfl,rfl,rfl⟩

theorem would_throw {h} (hot : Hot h) (message : Text) :
    SpeciesConstructor.Selected (spec message) h 0
      (.throwValue (.object h.nodes.length),(h.allocate (thrown message)).2) := by
  have first : get (spec message).getter h 0 ctorKey (.object 0) (spec message).fuel =
      some (.normal (.object 2),h) :=
    get_iff.mp ⟨_,.own hot.1 rfl,.data (w:=true) (e:=true) (c:=true)⟩
  have second : get (spec message).getter h 2 (.symbol (spec message).species) (.object 2) (spec message).fuel =
      some (.throwValue (.object h.nodes.length),(h.allocate (thrown message)).2) := by
    apply get_iff.mp
    have getter : (spec message).getter 5 (.object 2) [] h =
        (.throwValue (.object h.nodes.length),(h.allocate (thrown message)).2) := rfl
    exact ⟨_,.own hot.2 rfl,getter ▸ Objects.Read.getter
      (g:=5) (e:=true) (c:=true)⟩
  apply SpeciesConstructor.run_iff.mp
  rw [SpeciesConstructor.run,first]
  change SpeciesConstructor.inspect (spec message) (.object 2) h = _
  rw [SpeciesConstructor.inspect,second]
  rfl

theorem batch_hot {xs src h t} (steps : Batch src xs h t) (hot : Hot h) : Hot t :=
  ⟨steps.frame _ _ hot.1,steps.frame _ _ hot.2⟩

end JsProof.Test262.SmTypedClone

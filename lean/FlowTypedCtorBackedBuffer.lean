import FlowTypedCtorBackedView
import FlowTypedCtorProtoLookup

/-! Resolve ArrayBuffer.prototype from the intrinsic constructor.
Source and target prototype chains are separate. No source species
getter is called on this path. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorBackedComposition
open TypedCtorBacked
open Flow.Linear (Code machine expansion effect sequence fetch isolate isolate_iff)
open Objects.TypedArrays (Element Witness)
open TypedArrayStates (bufferId)
open TypedArrayFamily (Factory Features address projection)
open TypedCtorNewComposition (executeAt executeAt_iff expect expect_iff)
open TypedArrayFactoryComposition (followed required)
open TypedIntrinsic (dispatch dispatches read read_iff)
open DataViewFlow (Trace)
variable {p : TypedCtorBacked.Program} {e d : Element} {n : Nat} {shared le : Bool}
  {w : Witness}
open TypedCtorBacked.Buffer (before after calls lookup Observed)
open TypedCtorCopy (makeBuffer buffer destination)
open Objects.TypedArrays.Copy (Route plan)
open Objects.SpeciesConstructor (ctorKey)
open Objects.ConstructorRealm (protoKey)
open TypedCtorNew (World)

def place (w : Witness) (d : Element) : Code World Nat :=
  match Route.reply d destination (plan w d) with
  | .normal _ => Flow.Linear.emit fun h => h.allocate buffer
  | _ => .blocked "no backing store on failed copy"

theorem place_iff {h t : World} {i : Nat} :
    Trace (place w d) h i t ↔ makeBuffer w d h = some (i,t) := by
  rw [Trace,Flow.Linear.trace_iff,place,makeBuffer]
  cases Route.reply d destination (plan w d) <;> exact Iff.rfl

def allocate (shared : Bool) (w : Witness) (d : Element) : Code Unit Unit :=
  let initial := before shared
  let result := after shared
  (executeAt (Flow.ConstructorLookup.read (dispatch (calls shared)) (Buffer.lookup shared) 4 (fun _ => 1))
    initial (.normal 1) initial).bind fun _ =>
  (executeAt (place w d) initial Buffer.id result).bind fun _ =>
  (expect (initial.node Buffer.id = none ∧ result.node Buffer.id = some buffer)).bind fun _ =>
  expect (initial.node 0 = result.node 0 ∧ Buffer.id ≠ 0)

theorem allocate_iff : Trace (allocate shared w d) () () () ↔
    Objects.ConstructorRealm.Read (Buffer.lookup shared) 4 (fun _ => 1) (before shared)
      (.normal 1,before shared) ∧
    makeBuffer w d (before shared) = some (Buffer.id,after shared) ∧
    ((before shared).node Buffer.id = none ∧ (after shared).node Buffer.id = some buffer) ∧
    ((before shared).node 0 = (after shared).node 0 ∧ Buffer.id ≠ 0) := by
  rw [allocate]
  dsimp only
  rw [followed,executeAt_iff,followed,executeAt_iff,place_iff,followed,expect_iff,expect_iff]
  exact and_congr (Flow.ConstructorLookup.direct (op:=Buffer.lookup shared)
    (dispatches (calls shared))) Iff.rfl

def property (shared : Bool) (i : Nat) (key : Objects.Key) (fuel found : Nat) : Code Unit Unit :=
  executeAt (read (calls shared) i key fuel) (after shared) (.normal (.object found)) (after shared)

theorem property_iff {i fuel found : Nat} {key : Objects.Key} :
    Trace (property shared i key fuel found) () () () ↔
      Objects.Get (calls shared) (after shared) i key (.object i) fuel
        (.normal (.object found),after shared) := by
  rw [property,executeAt_iff,Trace,Flow.VM.execution_iff,read_iff]

def inspect (shared : Bool) (w : Witness) (d : Element) : Code Unit Unit :=
  (allocate shared w d).bind fun _ =>
  (property shared Buffer.id Objects.Prototypes.legacyKey 3 1).bind fun _ =>
  (property shared 4 protoKey 1 1).bind fun _ =>
  (property shared Buffer.id ctorKey 2 4).bind fun _ =>
  property shared 0 ctorKey 2 6

theorem inspect_iff : Trace (inspect shared w d) () () () ↔ Observed shared w d := by
  rw [inspect,followed,allocate_iff,followed,property_iff,followed,property_iff,followed,
    property_iff,property_iff]
  exact ⟨fun ⟨⟨c,a,f,r⟩,p,o,b,s⟩ => ⟨c,a,f,r,p,o,b,s⟩,fun ok =>
    ⟨⟨ok.constructor,ok.allocated,ok.fresh,ok.retained⟩,ok.prototype,ok.ordinary,
      ok.property,ok.other⟩⟩

end JsProof.Test262.TypedCtorBackedComposition

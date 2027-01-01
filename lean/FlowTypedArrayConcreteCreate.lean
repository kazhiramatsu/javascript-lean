import FlowTypedArrayMember
import FlowTypedArrayBrandAllocate
import Test262TypedArrayConcrete

/-! A new concrete instance obtains its prototype through the ordinary
read and then allocates a buffer and view. Preserve the original
precondition that the intrinsic prototype precedes the fresh slots. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayConcreteComposition
open Objects (Calls Heap ObjectId Descriptor)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Field address projection holderNode holder_node)
open TypedArrayBrands (Node Store)
open TypedArrayInstances (Getter initial created)
open TypedArrayChecks (Target)
open TypedArrayConcrete (Throwing proto)
open Flow (Runs)
variable {site : Target} {expected : BuiltinProbe.Expectation} {field : Field}
  {kind other : Element} {fb : Calls Unit}
open Flow.Linear (Code machine expansion effect require require_iff isolate)
open TypedArrayBrands (Observation V)
variable {getter : Getter} {out : Objects.Completion V} {th : Throwing}
open TypedArrayInstances (Created PrototypeRead Reflects)
open TypedArrayBrandComposition (typed typed_eq)
variable {W : Type} {s t : W} {state : Store} {count : Nat}

def prototype (fb : Calls Unit) (kind : Element) : Code W Unit :=
  let id := address .constructor kind
  let key := TypedArrayProperties.propertyKey (.named "prototype")
  (isolate (projection kind .constructor (.named "prototype"))
    (TypedIntrinsic.read fb id key 1)).bind fun result =>
      require (result.1 = .normal (.object (address .prototype kind))) (.done ())

theorem prototype_iff :
    Runs machine (prototype fb kind) s () t ↔
    PrototypeRead kind (address .prototype kind) ∧ s = t := by
  have lookup := TypedArrayInstances.prototype_read kind
  rw [prototype]
  dsimp only
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨⟨_,_⟩,_,move,more⟩
    obtain ⟨_,done⟩ := require_iff.mp more
    cases done
    exact ⟨lookup,(Flow.Linear.isolate_iff.mp move).2⟩
  · rintro ⟨reads,rfl⟩
    exact ⟨(_,_),_,Flow.Linear.isolate_iff.mpr
      ⟨TypedIntrinsic.read_iff.mpr (reads fb),rfl⟩,require_iff.mpr ⟨rfl,.done⟩⟩

def create (fb : Calls Unit) (kind : Element) (count : Nat) : Code Store Unit :=
  require ((Node.concrete kind).constructible = true) <|
    (prototype fb kind).bind fun _ =>
    .read fun start =>
      (typed kind count).bind fun result =>
        .read fun h =>
          require (address .prototype kind < start.next ∧
            start.next < (start.withBuffer kind count).next ∧
            (start.withBuffer kind count).next < h.next) <|
          require (Objects.TypedArrays.validate h.slots h.load result =
            .normal ⟨(start.withBuffer kind count).next,start.view kind count,
              .live (count*kind.bytes)⟩) (.done ())

theorem create_iff {last : Store} :
    Runs machine (create fb kind count) state () last ↔
    Created kind count state ∧ last = state.withArray kind count := by
  rw [create,require_iff,Runs.bind_iff]
  constructor
  · rintro ⟨constructible,⟨⟩,_,read,alloc⟩
    obtain ⟨access,rfl⟩ := prototype_iff.mp read
    obtain ⟨_,_,built,next⟩ := Flow.Linear.joined.mp (Runs.read_iff.mp alloc)
    rw [typed_eq] at built
    cases built
    obtain ⟨fresh,rest⟩ := require_iff.mp (Runs.read_iff.mp next)
    obtain ⟨view,done⟩ := require_iff.mp rest
    cases done
    exact ⟨⟨constructible,access,rfl,view,fresh⟩,rfl⟩
  · rintro ⟨created,rfl⟩
    exact ⟨created.constructible,(),state,prototype_iff.mpr ⟨created.reads,rfl⟩,
      .read (Flow.Linear.joined.mpr ⟨_,_,typed_eq ..,.read (require_iff.mpr
        ⟨created.distinct,require_iff.mpr ⟨created.witness,.done⟩⟩)⟩)⟩

end JsProof.Test262.TypedArrayConcreteComposition

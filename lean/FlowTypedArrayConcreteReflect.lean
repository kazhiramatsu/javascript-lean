import FlowTypedArrayConcreteCreate

/-! Reflect.construct uses an ordinary target. The concrete constructor
only determines the prototype of the ordinary allocation. The following
new-expression allocates its own typed buffer and view. -/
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
open TypedArrayFamily (firstFresh)
variable {S : Type} {h last : Heap S} {answer : Bool}

def ordinary (fb : Calls Unit) (kind : Element) : Code (Heap S) ObjectId :=
  require (Constructors.isConstructor .ordinary = true) <|
  require ((Node.concrete kind).callable = true ∧ (Node.concrete kind).constructible = true) <|
  (prototype fb kind).bind fun _ =>
    (Flow.Linear.emit (fun h : Heap S => h.allocate (created kind))).bind fun id =>
      .read fun current =>
        require (current.node id = some (created kind) ∧
          (created kind).prototype = some (address .prototype kind) ∧
          address .prototype kind < id) (.done id)

theorem ordinary_iff {id : ObjectId} :
    Runs machine (ordinary fb kind) h id last ↔
    let pair := h.allocate (created kind)
    PrototypeRead kind (address .prototype kind) ∧ pair.2.node pair.1 = some (created kind) ∧
    (created kind).prototype = some (address .prototype kind) ∧
    address .prototype kind < pair.1 ∧ id = pair.1 ∧ last = pair.2 := by
  rw [ordinary,require_iff,require_iff,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,⟨⟩,_,read,next⟩
    obtain ⟨access,rfl⟩ := prototype_iff.mp read
    obtain ⟨_,_,fresh,check⟩ := Flow.Linear.joined.mp next
    rw [Flow.Linear.emit_effect] at fresh
    cases fresh
    obtain ⟨⟨node,proto,before⟩,done⟩ := require_iff.mp (Runs.read_iff.mp check)
    cases done
    exact ⟨access,node,proto,before,rfl,rfl⟩
  · rintro ⟨access,node,proto,before,rfl,rfl⟩
    exact ⟨rfl,⟨rfl,rfl⟩,(),h,prototype_iff.mpr ⟨access,rfl⟩,Flow.Linear.joined.mpr
      ⟨_,_,Flow.Linear.emit_effect ..,.read (require_iff.mpr ⟨⟨node,proto,before⟩,.done⟩)⟩⟩

def sequence (fb : Calls Unit) (h : Heap S) (kind : Element) (answer : Bool) :
    Code Store (ObjectId × Heap S) :=
  (isolate h (ordinary fb kind)).bind fun pair =>
    require (Harness.accepts (some true) (.flag true) (.flag answer) = true) <|
      (create fb kind 0).bind fun _ => .done pair

def Reflected (kind : Element) (answer : Bool) :=
  ∀ (fb : Calls Unit) (S : Type) (h : Heap S), firstFresh ≤ h.nodes.length →
    Flow.VM.Trace expansion (Flow.VM.start (sequence fb h kind answer) initial)
      (Flow.VM.start (.done (h.allocate (created kind))) (initial.withArray kind 0))

theorem reflected_iff :
    Reflected kind answer ↔ Reflects kind ∧ (Node.concrete kind).constructible = answer ∧
      Harness.Returns (some true) (.flag true) (.flag answer) ∧ Created kind 0 initial := by
  constructor
  · intro all
    let fb : Calls Unit := fun _ _ _ h => (.typeError,h)
    have atHeap := fun (S : Type) (h : Heap S) (fresh : firstFresh ≤ h.nodes.length) =>
      Runs.bind_iff.mp (Flow.VM.execution_iff.mp (all fb S h fresh))
    let sample : Heap Unit := ⟨List.replicate firstFresh {},()⟩
    obtain ⟨⟨_,_⟩,_,built,checked⟩ := atHeap Unit sample (by
      change firstFresh ≤ (List.replicate firstFresh ({} : Objects.Object)).length
      rw [List.length_replicate]
      exact Nat.le_refl _)
    obtain ⟨ran,rfl⟩ := Flow.Linear.isolate_iff.mp built
    have reads := (ordinary_iff.mp ran).1
    obtain ⟨ok,rest⟩ := require_iff.mp checked
    obtain ⟨⟨⟩,_,new,_⟩ := Runs.bind_iff.mp rest
    have ret := (Harness.accepts_iff ..).mp ok
    have eq : (Node.concrete kind).constructible = answer := by
      cases answer
      · cases ret with | sameValue same => cases (Harness.same_iff ..).mp same
      · rfl
    refine ⟨⟨.ordinary,rfl,rfl,reads,?_⟩,eq,ret,(create_iff.mp new).1⟩
    intro S h fresh
    obtain ⟨⟨_,_⟩,_,made,_⟩ := atHeap S h fresh
    obtain ⟨_,node,proto,before,_⟩ := ordinary_iff.mp (Flow.Linear.isolate_iff.mp made).1
    exact ⟨node,proto,before⟩
  · rintro ⟨reflects,_,checked,new⟩ fb S h fresh
    obtain ⟨node,proto,before⟩ := reflects.allocation S h fresh
    exact Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr ⟨(_, _),_,Flow.Linear.isolate_iff.mpr
      ⟨ordinary_iff.mpr ⟨reflects.reads,node,proto,before,rfl,rfl⟩,rfl⟩,require_iff.mpr
      ⟨(Harness.accepts_iff ..).mpr checked,Runs.bind (create_iff.mpr ⟨new,rfl⟩) .done⟩⟩)

end JsProof.Test262.TypedArrayConcreteComposition

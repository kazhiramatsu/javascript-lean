import FlowBufferViewData

/-!
Run each selected factory using the shared constructor machine.
The derived route also retrieves the prototype, and the buffer
route checks the backing getter before inspecting its return value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferViewComposition
open Values Objects Objects.Buffers Objects.Buffers.Viewed Flow.Linear Flow.Linear.Sample
open BufferView LinearSweep
open TypedArrays
open TypedArrayFamily (Factory Visits visits_iff)
open TypedArrayStates (target bufferId)
variable {p : BufferView.Program} {strict alias answer : Bool} {arg : Argument} {n : Nat}
  {e : Element} {f : Factory} {b : Batch}


open TypedArrayFactoryComposition (actual build build_iff)

def construct (e : Element) (f : Factory) : Code Unit Unit :=
  (build input e f).bind fun v => Flow.Linear.require (v = actual input e f) (.done ())

theorem construct_iff :
    Seen (construct e f) () ↔ TypedArraySetup.Built input e f := by
  rw [construct,composed]
  constructor
  · rintro ⟨_,ok,_⟩;exact (build_iff.mp ok).1
  · intro ok;exact ⟨_,build_iff.mpr ⟨ok,rfl⟩,required.mpr ⟨rfl,done.mpr rfl⟩⟩

def superView : Code Unit Unit :=
  fetch (get (readBuffer {}) (realm true) (tag true) (key "prototype") (.object (tag true)) 1) fun
    | (.normal (.object i),_) => Flow.Linear.require (i = home true) (.done ())
    | _ => .blocked "missing derived prototype"

theorem superView_iff : Seen superView () ↔ Inherits true := by
  constructor
  · intro _;exact inherits _
  · intro _;rw [Seen,trace_iff];rfl

def created (e : Element) (f : Factory) : Mode → Code Unit Unit
  | .constructorValue =>
    Flow.Linear.require (f = .passthrough) <|
    Flow.Linear.require ((TypedArrayBrands.Node.concrete e).constructible = true) (.done ())
  | .direct | .buffer => construct e f
  | .derived => superView.bind fun _ => construct e f

theorem created_iff {m : Mode} : Seen (created e f m) () ↔ Prepared e f m := by
  cases m with
  | constructorValue =>
    rw [created,required,required]
    constructor
    · rintro ⟨choice,ctor,_⟩;exact .constructorValue choice ctor
    · intro ready
      cases ready with | constructorValue a c => exact ⟨a,c,done.mpr rfl⟩
  | direct =>
    rw [created,construct_iff]
    exact ⟨Prepared.direct,fun ok => by cases ok with | direct made => exact made⟩
  | derived =>
    rw [created,followed,superView_iff,construct_iff]
    exact ⟨fun ⟨a,c⟩ => .derived a c,fun ok => by cases ok with | derived a c => exact ⟨a,c⟩⟩
  | buffer =>
    rw [created,construct_iff]
    exact ⟨fun made => .buffer made (read_backing ..),fun ok => by cases ok with | buffer a _ => exact a⟩

def brand (alias : Bool) (e : Element) (f : Factory) : Mode → Code Unit Bool
  | .constructorValue => probe {typed := TypedArrayInstances.initial.slots} alias
      [.object (TypedArrayFamily.address .constructor e)]
  | .direct | .derived => probe (typedSlots (underlying e f) (.live 0)) alias [target]
  | .buffer =>
    fetch (backingRead (underlying e f) (.live 0)) fun
      | .returned v => probe (typedSlots (underlying e f) (.live 0)) alias [v]
      | _ => .blocked "buffer accessor failed"

theorem brand_eq (al : Bool) (e : Element) (f : Factory) (m : Mode) :
    effect (brand al e f m) () = (typed al m e f).map fun v => (v,()) := by
  cases m with
  | buffer =>
    rw [brand,typed]
    dsimp only
    rw [read_backing,fetch]
    exact probe_eq ..
  | _ => rw [brand,probe_eq];rfl

def one (b : Batch) (f : Factory) (e : Element) : Code Unit Nat :=
  (created e f b.mode).bind fun _ =>
  (brand b.alias e f b.mode).bind fun v => Flow.Linear.require (v = b.expected) (.done 1)

theorem one_iff :
    Seen (one b f e) n ↔
      (Prepared e f b.mode ∧ typed b.alias b.mode e f = some b.expected) ∧ n = 1 := by
  rw [one,followed,created_iff,composed,and_assoc]
  apply and_congr_right
  intro _
  rw [typed_result]
  constructor
  · rintro ⟨v,seen,last⟩
    obtain ⟨eq,count⟩ := required.mp last
    rw [Seen,trace_iff,brand_eq,typed_result] at seen
    cases seen
    exact ⟨congrArg some eq,done.mp count⟩
  · rintro ⟨eq,rfl⟩
    refine ⟨b.expected,?_,required.mpr ⟨rfl,done.mpr rfl⟩⟩
    rw [Seen,trace_iff,brand_eq,typed_result,eq];rfl

end JsProof.Test262.BufferViewComposition

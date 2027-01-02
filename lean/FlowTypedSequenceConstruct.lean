import FlowTypedSequenceBuffer
import FlowTypedCtorProtoLookup

/-! Read the concrete constructor prototype and allocate the fresh
receiver before reading the source iterator. The object-input relation
only starts when receiver creation returns a normal result. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedSequence
open Linear (Code effect machine emit fetch sequence)
open Objects (ObjectId Key Heap)
open Objects.TypedArrays.Static (Context Frame End Phase Ops Operation Action)
open Objects.TypedArrays
open Objects.Assignment.Closing (Hooks)
open Objects.Iteration (Record Move)
open Test262.TypedIntrinsic (read read_iff dispatch dispatches)
variable {S A : Type} {h t : Heap S} {ops : Ops S} {hooks : Hooks S}
  {ctx : Context} {p q : Frame} {out : End S} {i : ObjectId} {fuel : Nat}
variable {input : ObjectInput.Ops S} {kind : Element} {port : Port S}
  {a : ObjectInput.Request} {r : Static.Route}
open Objects.ConstructorRealm (instanceObject Realm)

def fresh (proto : ObjectId) : Code (Heap S) (Objects.Completion ObjectId) :=
  .read fun h =>
    let pair := h.allocate (instanceObject proto)
    .write pair.2 (.done (.normal pair.1))

def create (op : Objects.ConstructorRealm.Ops S) (ctor : ObjectId) :=
  ObjectEffect.next
    (ConstructorLookup.read (dispatch op.calls) op ctor Realm.objectPrototype) fresh

theorem create_iff {op : Objects.ConstructorRealm.Ops S} {ctor : ObjectId} {id : ObjectId} :
    Runs machine (create op ctor) h (.normal id) t ↔
      Objects.ConstructorRealm.Created op ctor h (.normal id,t) := by
  have formed : ∀ proto, Effect.Implements machine (fresh proto)
      (fun u : Heap S => some (.normal (u.allocate (instanceObject proto)).1,
                                (u.allocate (instanceObject proto)).2)) := by
    intro proto u result v
    rw [fresh,Runs.read_iff,Runs.write_iff,Runs.done_iff,Option.some.injEq,Prod.mk.injEq]
  have start : Effect.Implements machine
      (ConstructorLookup.read (dispatch op.calls) op ctor Realm.objectPrototype)
      (Objects.ConstructorRealm.read op ctor Realm.objectPrototype) :=
    ConstructorLookup.read_iff (op:=op) (dispatches op.calls) ctor Realm.objectPrototype
  rw [create,ObjectEffect.chain start formed,← Objects.ConstructorRealm.create_iff]
  rfl

def enter (input : ObjectInput.Ops S) (a : ObjectInput.Request) : Code (Heap S) ObjectId :=
  .read fun h =>
    (create (ObjectInput.prototype input h) a.ctor).bind fun
      | .normal i => .done i
      | _ => .blocked "receiver creation did not complete normally"

theorem enter_iff :
    Runs machine (enter input a) h i t ↔
      Objects.ConstructorRealm.Created (ObjectInput.prototype input h) a.ctor h (.normal i,t) := by
  rw [enter,Runs.read_iff,Runs.bind_iff,← create_iff]
  constructor
  · rintro ⟨answer,_,got,last⟩
    cases answer <;> cases last
    exact got
  · exact fun ran => ⟨.normal i,t,ran,.done⟩

def construct (port : Port S) (input : ObjectInput.Ops S) (kind : Element)
    (a : ObjectInput.Request) (fuel : Nat) :=
  (enter input a).bind fun target =>
    drive (inputFrame port input kind target) fuel (.source a.arg a.iterator)

def Constructed (port : Port S) (input : ObjectInput.Ops S) (kind : Element)
    (a : ObjectInput.Request) (h : Heap S) (out : End S) :=
  ∃ n, VM.Trace Linear.expansion (VM.start (construct port input kind a n) h)
    (VM.start (.done (out.phase,out.status)) out.heap)

theorem construct_iff (ok : Models port (ObjectInput.shared input)) :
    Constructed port input kind a h out ↔ ObjectInput.Constructs input kind a h out := by
  constructor
  · rintro ⟨n,ran⟩
    obtain ⟨id,created,placed,used⟩ := Runs.bind_iff.mp (VM.execution_iff.mp ran)
    exact ⟨id,created,enter_iff.mp placed,(input_iff ok).mp ⟨n,VM.execution_iff.mpr used⟩⟩
  · rintro ⟨id,created,placed,used⟩
    obtain ⟨n,trace⟩ := (input_iff ok).mpr used
    exact ⟨n,VM.execution_iff.mpr ((enter_iff.mpr placed).bind (VM.execution_iff.mp trace))⟩

theorem constructed_iff :
    Constructed (standard (ObjectInput.shared input)) input kind a h out ↔
      ObjectInput.Constructs input kind a h out :=
  construct_iff (standard_models _)

theorem Constructed.unique {other : End S}
    (ok : Models port (ObjectInput.shared input))
    (one : Constructed port input kind a h out)
    (two : Constructed port input kind a h other) : out = other :=
  ((construct_iff ok).mp one).unique ((construct_iff ok).mp two)

end JsProof.Flow.TypedSequence

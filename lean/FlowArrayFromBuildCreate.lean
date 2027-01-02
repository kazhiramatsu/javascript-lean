import FlowArrayFromSuccess
import FlowIndexedRead
import Test262IteratorBuild

/-! A custom constructor obtains the prototype before allocating this,
then installs a distinct arguments object. Only the forwarding form uses
a strict Set. The other forms count calls or install the seed descriptor. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBuildComposition
open Flow.Linear (Code effect machine fetch insist require sequence)
open Flow (Runs)
open Objects (ObjectId Key)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)
open IteratorBuild
open GeneratorMeta (V key)
variable {p : IteratorBuild.Program} {h t : Memory} {i : ObjectId} {v : V}

open TypedIntrinsic (dispatch dispatches)

def forward (p : IteratorBuild.Program) (i args : ObjectId) :
    Code Memory (Objects.Completion ObjectId) :=
  .read fun h =>
    (Flow.OrdinaryAccess.strict (dispatch (invoke p)) i (key "args") (.object args)
      (.object i) h.nodes.length).bind fun
      | .normal _ => .done (.normal i)
      | _ => .blocked "forwarding failed"

theorem forward_effect (p : IteratorBuild.Program) (h : Memory) (i args : ObjectId) :
    effect (forward p i args) h = (do
      let (.normal _,t) ← Objects.strictSet (invoke p) h i (key "args") (.object args)
        (.object i) h.nodes.length | none
      return (.normal i,t)) := by
  rw [forward,effect,sequence,Flow.Linear.effect_of_implements
    (Flow.OrdinaryAccess.strict_iff (dispatches (invoke p)) _ _ _ _ _) h]
  apply Flow.Linear.continue_eq
  rintro ⟨out,t⟩
  cases out <;> rfl

def body (p : IteratorBuild.Program) (i args : ObjectId) :
    Code Memory (Objects.Completion ObjectId) :=
  match p with
  | .forward .. => forward p i args
  | .custom _ delta .. => .read fun h =>
    fetch (Compound.ArithmeticNumber.sum h.extra.count delta) fun count =>
      .write {h with extra := {h.extra with count,thisVal := .object i,args := some args}}
        (.done (.normal i))
  | .replace _ seed .. => .read fun h =>
    fetch (seeded seed) fun obj => .write (h.setNode i obj) (.done (.normal i))
  | _ => .blocked "unsupported custom constructor"

def custom (p : IteratorBuild.Program) (size : Option Nat) :
    Code Memory (Objects.Completion ObjectId) :=
  (Flow.IndexedRead.read Id.ctor (key "prototype")).bind fun proto =>
    insist (decide (proto = .object Id.customProto)) <| .read fun h =>
      let (i,t) := h.allocate customInstance
      .write t <| .read fun mid =>
        let (args,u) := mid.allocate (Objects.ArrayCallback.argumentRecord Id.root (ArrayFrom.args size))
        .write u (body p i args)

theorem custom_effect (p : IteratorBuild.Program) (size : Option Nat) (h : Memory) :
    effect (custom p size) h = IteratorBuild.custom p h size := by
  rw [custom,sequence,Flow.IndexedRead.read_effect,IteratorBuild.custom]
  cases Indexed.read h Id.ctor (key "prototype") with
  | none => rfl
  | some proto =>
    dsimp only [Option.map_some,Bind.bind,Option.bind]
    rw [Flow.Linear.test]
    apply Flow.Linear.continue_eq
    intro
    cases p with
    | forward => exact forward_effect _ _ _ _
    | custom => exact Flow.Linear.lookup_eq (fun _ => rfl)
    | replace => exact Flow.Linear.lookup_eq (fun _ => rfl)
    | _ => rfl

end JsProof.Test262.IteratorBuildComposition

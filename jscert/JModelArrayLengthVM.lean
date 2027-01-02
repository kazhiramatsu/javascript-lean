import FlowTypedFromTruncateLength
import FlowClassDescriptorCollect

/-!
Array length as a reusable operation on an arbitrary heap. Assignment
checks the current own descriptor before conversion. Definition converts
the property descriptor first. In both cases the two number conversions
run in sequence. Their effects precede validation, allocation and storage.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayLengthVM
open Flow Objects
open Arrays (lengthOf changeSize ordinary)
open Arrays.SetLength (Methods Request)
open Properties (Fields)
open Linear (Code machine effect fetch emit effect_of_implements)
open Test262.TypedPrimitiveComposition (after after_effect)
open RegExpSplit (uint)
variable {S : Type} {h t : Heap S} {ops : Methods S} {i : ObjectId}
  {r : Request} {d : Fields} {v : Objects.Value} {A : Type}

def Run (body : Code (Heap S) (Objects.Completion A)) (h : Heap S) (out : Outcome S A) :=
  VM.Trace Linear.expansion (VM.start body h) (VM.start (.done out.1) out.2)

theorem run_iff {body : Code (Heap S) (Objects.Completion A)} {out : Outcome S A} :
    Run body h out ↔ effect body h = some out :=
  Linear.trace_iff

def fire (call : Calls S) : OrdinaryAccess.Dispatcher S Empty Empty :=
  fun id self args => emit (call id self args)

theorem dispatched (call : Calls S) : OrdinaryAccess.Dispatches machine (fire call) call := by
  intro id self args h result t
  rw [fire,Linear.runs_iff,Linear.emit_effect]

def commit (proto i : ObjectId) (d : Fields) (x y : Values.Number) :
    Code (Heap S) (Objects.Completion Bool) :=
  if Arrays.SetLength.compare x y then .read fun h =>
    fetch (h.node i) fun o =>
      fetch (lengthOf o) fun size =>
        let result := changeSize o size.1 size.2 d (uint x)
        .write (h.setNode i result.2) (.done (.normal result.1))
  else emit (Arrays.SetLength.range proto)

theorem commit_effect (proto i : ObjectId) (d : Fields) (x y : Values.Number) (h : Heap S) :
    effect (commit proto i d x y) h = Arrays.SetLength.commit proto i d x y h := by
  rw [commit,Arrays.SetLength.commit]
  cases Arrays.SetLength.compare x y with
  | false => rfl
  | true =>
    rw [ite_eq_left (Eq.refl true),ite_eq_left (Eq.refl true),effect]
    apply Linear.lookup_eq
    intro o
    apply Linear.lookup_eq
    rintro ⟨n,w⟩
    rfl

def number (ops : Strings.Ops S) (v : Objects.Value) :
    Code (Heap S) (Objects.Completion Values.Number) :=
  PatternActions.number (Coercion.methods ops.conversion) ops v

theorem number_effect (ops : Strings.Ops S) (v : Objects.Value) (h : Heap S) :
    effect (number ops v) h = Strings.toNumber ops h v :=
  effect_of_implements (PatternActions.number_iff (Coercion.models machine _) _) _

def applyFields (ops : Methods S) (i : ObjectId) (d : Fields) :
    Code (Heap S) (Objects.Completion Bool) :=
  match d.value with
  | none => .read fun h => fetch (h.node i) fun o =>
    let result := ordinary o d
    .write (h.setNode i result.2) (.done (.normal result.1))
  | some value =>
    after (number ops.numbers value) fun first =>
      after (number ops.numbers value) fun second =>
        commit ops.rangeProto i d first second

theorem apply_effect (ops : Methods S) (i : ObjectId) (d : Fields) (h : Heap S) :
    effect (applyFields ops i d) h =
      Arrays.SetLength.apply ops.numbers ops.rangeProto i d h := by
  rw [applyFields,Arrays.SetLength.apply]
  cases d.value with
  | none =>
    rw [effect,Linear.lookup]
    cases h.node i <;> rfl
  | some v =>
    exact after_effect (number_effect _ _ h)
      (fun x t => after_effect (number_effect _ _ t) (fun y u => commit_effect _ _ d x y u))

theorem applied_iff {out : Outcome S Bool} :
    Run (applyFields ops i d) h out ↔ Arrays.SetLength.Applied ops.numbers ops.rangeProto i d h out := by
  rw [run_iff,apply_effect,Arrays.SetLength.applied_iff]

def underlying (ops : Methods S) (i : ObjectId) : Request → Code (Heap S) (Objects.Completion Bool)
  | .assign _ v | .reflect v =>
    ArrayLengthWrite.set (Coercion.methods ops.numbers.conversion) ops i v
  | .define _ attrs => .read fun h =>
    after (DescriptorEffect.descriptor ops.descriptor (fire ops.descriptor.call) h.nodes.length attrs)
      (applyFields ops i)

theorem underlying_effect (ops : Methods S) (i : ObjectId) (r : Request) (h : Heap S) :
    effect (underlying ops i r) h = Arrays.SetLength.underlying ops i r h := by
  cases r with
  | assign | reflect => exact ArrayLengthWrite.set_effect (Coercion.models machine _) _ _ _
  | define m attrs =>
    exact after_effect (effect_of_implements (DescriptorEffect.descriptor_iff
      (dispatched ops.descriptor.call) h.nodes.length attrs) h) (apply_effect ops i)

theorem evaluated_iff {out : Outcome S Bool} :
    Run (underlying ops i r) h out ↔ Arrays.SetLength.Evaluated ops i r h out := by
  rw [run_iff,underlying_effect,Arrays.SetLength.evaluated_iff]

def invoke (ops : Methods S) (i : ObjectId) (r : Request) :
    Code (Heap S) (Objects.Completion Objects.Value) :=
  (underlying ops i r).bind fun status => emit fun h => r.report i (status,h)

theorem invoke_effect (ops : Methods S) (i : ObjectId) (r : Request) (h : Heap S) :
    effect (invoke ops i r) h = Arrays.SetLength.invoke ops i r h := by
  rw [invoke,Linear.sequence,underlying_effect,Arrays.SetLength.invoke]
  cases Arrays.SetLength.underlying ops i r h with
  | none => rfl
  | some pair => cases pair; rfl

theorem invoked_iff {out : Outcome S Objects.Value} :
    Run (invoke ops i r) h out ↔ Arrays.SetLength.Invoked ops i r h out := by
  rw [run_iff,invoke_effect,Arrays.SetLength.invoked_iff]

theorem reported {out : Outcome S Objects.Value} :
    Run (invoke ops i r) h out ↔ ∃ raw, Run (underlying ops i r) h raw ∧ r.report i raw = out := by
  rw [invoked_iff,Arrays.SetLength.Invoked]
  exact exists_congr fun _ => and_congr evaluated_iff.symm Iff.rfl

theorem unique {out other : Outcome S A} {body : Code (Heap S) (Objects.Completion A)}
    (left : Run body h out) (right : Run body h other) : out = other :=
  Option.some.inj ((run_iff.mp left).symm.trans (run_iff.mp right))

end JsProof.JSCert.Registered.ArrayLengthVM

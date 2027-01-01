import FlowClassBorrowRead

/-! Look up the borrowed function in the original realm. Assignment
    and defineProperty transfer the same function identity using
    different descriptor rules. Neither creates a wrapper slot. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.BoxedMethod.MethodFlow
open Objects BoxedBrand
open Values (Datum Number)
open Flow.Linear (effect sequence fetch insist emit machine isolate)
open Flow (Runs)
open PrimitiveHome (key)

def sourceMethod (x : Transfer) (call : Calls State) : Code Unit :=
  (read call 1 x.method.family.name x.method.family.ctor).bind fun _ =>
  (read call x.method.family.ctor "prototype" x.method.family.proto).bind fun _ =>
  read call x.method.family.proto x.method.name x.method.id

theorem source_method (x call now) :
    Runs machine (sourceMethod x call) (x.receiver.heap now) () (x.receiver.heap now) := by
  obtain ⟨a,b,c⟩ := live x now
  exact Flow.Runs.bind_iff.mpr ⟨_,_,read_iff.mpr (a call),
    Flow.Runs.bind_iff.mpr ⟨_,_,read_iff.mpr (b call),read_iff.mpr (c call)⟩⟩

def descriptor (x : Transfer) : Code Unit :=
  match x.mode with
  | .assign => .done ()
  | .define => .read fun h =>
    let (id,t) := h.allocate x.literal
    insist (decide (id = 22)) <| .write t (.done ())

theorem descriptor_effect (x now) :
    effect (descriptor x) (x.receiver.heap now) = some ((),x.before now) := by
  rw [descriptor,Transfer.before]
  cases x.mode <;> rfl

def prepare (x : Transfer) (now : Number) (call : Calls State) : Code Unit :=
  (allocate x.receiver now).bind fun _ =>
  (sourceMethod x call).bind fun _ => descriptor x

theorem prepared (x now call) :
    effect (prepare x now call) initial = some ((),x.before now) := by
  rw [prepare,sequence,allocated]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,Flow.Linear.runs_iff.mp (source_method ..)]
  exact descriptor_effect ..

def check {A : Type} [DecidableEq A] (op : Code A) (expected : A) : Code Unit :=
  op.bind fun out => insist (decide (out = expected)) (.done ())

theorem checked {A} [DecidableEq A] {op : Code A} {expected s t} :
    Runs machine (check op expected) s () t ↔ Runs machine op s expected t := by
  rw [check,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨a,u,ran,last⟩
    obtain ⟨yes,done⟩ := Flow.Linear.insisting.mp last
    cases of_decide_eq_true yes
    cases done
    exact ran
  · exact fun ran => ⟨_,_,ran,Flow.Linear.insisting.mpr ⟨decide_eq_true rfl,.done⟩⟩

def commit (x : Transfer) (ops : Hooks) : Code Unit :=
  match x.mode with
  | .assign =>
    check (Flow.OrdinaryAccess.set (fire ops.call) freshId x.key x.value (.object freshId) 3)
      (.normal true)
  | .define =>
    check (Flow.DescriptorEffect.define .object ops (fire ops.call)
      2 (.object freshId) x.key (.object 22)) (.normal (.object freshId))

theorem commit_iff {x now} :
    (∀ ops, Runs machine (commit x ops) (x.before now) () (x.after now)) ↔ Committed x now := by
  unfold Committed commit
  cases x.mode with
  | assign =>
    constructor
    · intro all call
      have set := checked.mp (all (hooks call))
      exact Objects.set_iff.mpr ((Flow.OrdinaryAccess.set_iff (dispatches call) ..).mp set)
    · intro all ops
      apply checked.mpr
      exact (Flow.OrdinaryAccess.set_iff (dispatches ops.call) ..).mpr
        (Objects.set_iff.mp (all ops.call))
  | define =>
    constructor
    · intro all ops
      exact (Flow.DescriptorEffect.define_iff (dispatches ops.call) ..).mp (checked.mp (all ops))
    · intro all ops
      apply checked.mpr
      exact (Flow.DescriptorEffect.define_iff (dispatches ops.call) ..).mpr (all ops)

end JsProof.Test262.BoxedMethod.MethodFlow

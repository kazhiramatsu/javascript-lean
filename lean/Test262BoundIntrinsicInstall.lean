import Test262BoundIntrinsicCall

/-! BoundFunctionCreate preserves the target prototype, assigns a new
identity, and saves the receiver and captured arguments. The intrinsic
projection is fixed at the call site by checking its actual identity. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundIntrinsic
open Objects
open ObjectBox (World Brand)
open DescriptorScripts (V)
open Values (Datum Text)

inductive Action where
  | same (value : Datum)
  | loose (value : Datum)
  | typeOf (value : Datum)
  | put (k : Text) (value : Datum)
  | read (k : Text) (value : Datum)
  deriving Lean.ToExpr, Repr

structure Program where
  builtin : Builtin
  receiver : Datum
  captured : List Datum
  actual : List Datum
  actions : List Action
  deriving Lean.ToExpr, Repr

def initial : World :=
  (ObjectBox.initial.allocate (ObjectBox.functionObject Builtin.date.arity)).2

def installed (p : Program) : ObjectId × World :=
  initial.allocate (BoundProperties.make (some Brand.function.prototype) p.builtin.arity
    p.captured.length (Assignments.ascii p.builtin.spelling))

def frame (p : Program) : BoundForward.Binding :=
  ⟨p.builtin.target,.primitive p.receiver,p.captured.map Objects.Value.primitive⟩

def arguments (p : Program) :=
  p.captured.map Objects.Value.primitive ++ p.actual.map Objects.Value.primitive

theorem target_prototype (b : Builtin) :
    (initial.node b.target).bind Object.prototype = some Brand.function.prototype := by
  cases b <;> rfl

theorem target_length (b : Builtin) :
    (initial.node b.target).bind (fun o => o.own Assign.lengthKey) =
      some (BoundProperties.length b.arity) := by
  cases b <;> rfl

theorem fresh_wrapper (p : Program) :
    initial.node (installed p).1 = none ∧
    ((installed p).2.node (installed p).1).bind Object.prototype =
      (initial.node p.builtin.target).bind Object.prototype := by
  rw [target_prototype]
  exact ⟨rfl,rfl⟩

def dispatch (clock : Text) (b : Builtin) : BoundForward.Call ObjectBox.State :=
  fun h target _ args => do
    guard (target == b.target)
    let (v,t) ← intrinsic clock h args b
    return (.normal v,t)

def invoke (clock : Text) (p : Program) : Option (Outcome ObjectBox.State V) :=
  (frame p).invoke (dispatch clock p.builtin) (installed p).2 .undef
    (p.actual.map Objects.Value.primitive)

theorem forwarded (clock : Text) (p : Program) (self : V) :
    (frame p).invoke (dispatch clock p.builtin) (installed p).2 self
      (p.actual.map Objects.Value.primitive) = (do
        let (v,t) ← intrinsic clock (installed p).2 (arguments p) p.builtin
        return (.normal v,t)) := by
  obtain ⟨b,receiver,captured,actual,actions⟩ := p
  cases b <;> rfl

theorem invoked_iff {clock : Text} {p : Program} {v : V} {h : World} :
    invoke clock p = some (.normal v,h) ↔
      Invoked clock (installed p).2 (arguments p) p.builtin v h := by
  unfold invoke
  rw [forwarded,← intrinsic_iff]
  constructor
  · intro ok
    obtain ⟨⟨x,t⟩,called,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq;exact called
  · intro ok
    exact Assign.bind_some_iff.mpr ⟨(v,h),ok,rfl⟩

end JsProof.Test262.BoundIntrinsic

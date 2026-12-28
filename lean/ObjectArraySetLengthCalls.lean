import ObjectArraySetLengthLaws
import ObjectDefineProperty

/-!
Explicit public entry points for an array and its own data length.
A direct assignment and Reflect.set use this array as receiver.
A nonwritable length stops Set before any RHS number conversion.
Object and Reflect definitions perform ToPropertyDescriptor first.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Arrays.SetLength
open Values

open Assign (lengthKey)
open Outcome (after Follows)

structure Methods (S : Type) where
  numbers : Code S
  descriptor : Properties.Hooks S
  rangeProto : ObjectId

inductive Request where
  | define (mode : Properties.Method) (attributes : Value)
  | assign (strict : Bool) (rhs : Value)
  | reflect (rhs : Value)
  deriving Repr, Lean.ToExpr

variable {S : Type}

def set (ops : Methods S) (i : ObjectId) (v : Value) (h : Heap S) :
    Option (Outcome S Bool) := do
  let o ← h.node i
  let some (.data _ w false false) := o.own lengthKey | none
  if w then apply ops.numbers ops.rangeProto i {value:=some v} h
  else return (.normal false,h)

def setResult (strict : Bool) (v : Value) (out : Outcome S Bool) :=
  if strict then strictResult v out else out.map fun _ => v

def Request.report (i : ObjectId) (r : Request) (out : Outcome S Bool) : Outcome S Value :=
  match r with
  | .define m _ =>
    match out.1 with
    | .normal b => (m.result i b,out.2)
    | .throwValue e => (.throwValue e,out.2)
    | .typeError => (.typeError,out.2)
  | .assign strict v => setResult strict v out
  | .reflect _ => out.map fun b => .primitive (.flag b)

def underlying (ops : Methods S) (i : ObjectId) (r : Request) (h : Heap S) :=
  match r with
  | .assign _ v | .reflect v => set ops i v h
  | .define _ attrs =>
    after (Properties.toDescriptor ops.descriptor h h.nodes.length attrs)
      fun d => apply ops.numbers ops.rangeProto i d

def invoke (ops : Methods S) (i : ObjectId) (r : Request) (h : Heap S) :=
  (underlying ops i r h).map (Request.report i r)

inductive Sets (ops : Methods S) (i : ObjectId) (v : Value) (h : Heap S) :
    Outcome S Bool → Prop where
  | rejected : h.node i = some o → o.own lengthKey = some (.data old false false false) →
      Sets ops i v h (.normal false,h)
  | write : h.node i = some o → o.own lengthKey = some (.data old true false false) →
      Applied ops.numbers ops.rangeProto i {value:=some v} h result → Sets ops i v h result

def Evaluated (ops : Methods S) (i : ObjectId) (r : Request) (h : Heap S)
    (out : Outcome S Bool) : Prop :=
  match r with
  | .assign _ v | .reflect v => Sets ops i v h out
  | .define _ attrs =>
    Outcome.Then (Properties.toDescriptor ops.descriptor h h.nodes.length attrs)
      (fun d => Applied ops.numbers ops.rangeProto i d) out

def Invoked (ops : Methods S) (i : ObjectId) (r : Request) (h : Heap S)
    (status : Outcome S Value) : Prop :=
  ∃ out, Evaluated ops i r h out ∧ Request.report i r out = status

variable {ops : Methods S} {i : ObjectId} {r : Request} {v : Value}
  {h : Heap S} {out : Outcome S Bool} {status : Outcome S Value}

theorem set_iff : set ops i v h = some out ↔ Sets ops i v h out := by
  constructor
  · intro ok
    obtain ⟨o,node,step⟩ := Assign.bind_some_iff.mp ok
    cases own : o.own lengthKey with
    | none => rw [own] at step;cases step
    | some d =>
      rw [own] at step
      cases d with
      | accessor => cases step
      | data old w e c =>
        cases e <;> cases c
        · cases w
          · cases step; exact .rejected node own
          · exact .write node own (applied_iff.mp step)
        all_goals cases step
  · intro done
    cases done with
    | rejected node locked =>
      refine Assign.bind_some_iff.mpr ⟨_,node,?_⟩
      rw [locked];rfl
    | write node open' ok =>
      refine Assign.bind_some_iff.mpr ⟨_,node,?_⟩
      rw [open'];exact applied_iff.mpr ok

theorem evaluated_iff : underlying ops i r h = some out ↔ Evaluated ops i r h out := by
  cases r with
  | assign | reflect => exact set_iff
  | define => exact Outcome.then_iff fun _ _ => applied_iff

theorem invoked_iff : invoke ops i r h = some status ↔ Invoked ops i r h status := by
  constructor
  · intro ok
    obtain ⟨answer,done,reported⟩ := Assign.map_some ok
    exact ⟨_,evaluated_iff.mp done,reported⟩
  · rintro ⟨answer,done,reported⟩
    rw [invoke,evaluated_iff.mpr done];exact congrArg some reported

theorem report_abrupt (r : Request) (h : Heap S) (i : ObjectId) (v : Value) :
    r.report i (.throwValue v,h) = (.throwValue v,h) := by
  cases r with
  | assign strict _ => cases strict <;> rfl
  | _ => rfl

theorem locked_first {o : Object} (atSlot : h.node i = some o)
    (locked : o.own lengthKey = some (.data old false false false)) (ops : Methods S)
    (v : Value) :
    Invoked ops i (.assign true v) h (.typeError,h) ∧
    Invoked ops i (.assign false v) h (.normal v,h) ∧
    Invoked ops i (.reflect v) h (.normal (.primitive (.flag false)),h) := by
  have failed : Sets ops i v h (.normal false,h) := .rejected atSlot locked
  exact ⟨⟨_,failed,rfl⟩,⟨_,failed,rfl⟩,⟨_,failed,rfl⟩⟩

end JsProof.Objects.Arrays.SetLength

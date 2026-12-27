import Test262ClassFieldValueInitialize

/-!
Observations evaluate calls before looking up a possible metadata
property. Comparisons can use the selected constructor or instance
identity. Statement calls keep their effects even when the return
value is discarded.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassFieldValue
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain constant)
open JsProof.Test262.Runtime (Lexeme)
open FunctionMetadata (ascii)
open Objects.ClassDefinition (Defined)

def Expected.eval (s : State) : Expected → Option V
  | .literal d => some (.primitive d)
  | .receiver stat => (s.receiver stat).map Value.object

def Query.first (q : Query) (s : State) (i : ObjectId) : Option (V × State) := do
  if q.call then return ← ClassFieldValue.call s i q.field
  return (← ObjectBox.read s.heap i (key q.field),s)

def First (q : Query) (s : State) (i : ObjectId) (v : V) (t : State) :=
  if q.call then Called s i q.field v t
  else ObjectBox.read s.heap i (key q.field) = some v ∧ s = t

def project (s : State) (v : V) : Option String → Option V
  | none => some v
  | some name => do
    let .object id := v | none
    ObjectBox.read s.heap id (key name)

def Projected (s : State) (v : V) (name : Option String) (w : V) :=
  match name with
  | none => v = w
  | some keyName => ∃ id : ObjectId, v = Value.object id ∧ ObjectBox.read s.heap id (key keyName) = some w

def Query.run (q : Query) (s : State) (want : Expected) : Option State := do
  let i ← s.receiver q.stat
  let (v,t) ← q.first s i
  let w ← project t v q.metadata
  guard (decide (want.eval t = some w))
  return t

def Queried (q : Query) (s : State) (want : Expected) (t : State) :=
  ∃ i v w, s.receiver q.stat = some i ∧ First q s i v t ∧
    Projected t v q.metadata w ∧ want.eval t = some w

def step (s : State) : Command → Option State
  | .call stat name => do
    let i ← s.receiver stat
    return (← call s i name).2
  | .same q want => q.run s want

def Step (s : State) : Command → State → Prop
  | .call stat name,t => ∃ i v, s.receiver stat = some i ∧ Called s i name v t
  | .same q want,t => Queried q s want t

def runAll (s : State) : List Command → Option State
  | [] => some s
  | cmd::rest => (step s cmd).bind fun t => runAll t rest

inductive Runs : State → List Command → State → Prop where
  | done (s) : Runs s [] s
  | next {s t u cmd rest} : Step s cmd t → Runs t rest u → Runs s (cmd::rest) u

variable {s t : State} {q : Query} {i : ObjectId} {v w : V}
  {name : Option String} {want : Expected} {cmd : Command} {cmds : List Command}

theorem first_iff : q.first s i = some (v,t) ↔ First q s i v t := by
  unfold Query.first First
  cases q.call with
  | true => exact call_iff
  | false =>
    constructor
    · intro ok
      obtain ⟨_,read,done⟩ := unpack ok
      cases done
      exact ⟨read,rfl⟩
    · rintro ⟨read,rfl⟩;exact repack read rfl

theorem projected_iff : project s v name = some w ↔ Projected s v name w := by
  cases name with
  | none => exact ⟨Option.some.inj,congrArg some⟩
  | some name =>
    constructor
    · intro ok
      cases v with
      | object id => exact ⟨id,rfl,ok⟩
      | _ => cases ok
    · rintro ⟨_,rfl,read⟩;exact read

theorem query_iff : q.run s want = some t ↔ Queried q s want t := by
  constructor
  · intro ok
    obtain ⟨_,recv,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,first,ok⟩ := unpack ok
    obtain ⟨_,second,ok⟩ := unpack ok
    obtain ⟨_,checked,done⟩ := unpack ok
    cases done
    exact ⟨_,_,_,recv,first_iff.mp first,projected_iff.mp second,of_decide_eq_true (guarded checked)⟩
  · rintro ⟨_,_,_,recv,first,second,checked⟩
    unfold Query.run
    exact repack recv (repack (first_iff.mpr first) (repack (projected_iff.mpr second)
      (by rw [decide_eq_true checked];rfl)))

theorem step_iff : step s cmd = some t ↔ Step s cmd t := by
  cases cmd with
  | same => exact query_iff
  | call =>
    constructor
    · intro ok
      obtain ⟨_,recv,ok⟩ := unpack ok
      obtain ⟨⟨_,_⟩,ran,done⟩ := unpack ok
      cases done
      exact ⟨_,_,recv,call_iff.mp ran⟩
    · rintro ⟨_,_,recv,ran⟩
      exact repack recv (repack (call_iff.mpr ran) rfl)

theorem runAll_iff : runAll s cmds = some t ↔ Runs s cmds t := by
  induction cmds generalizing s with
  | nil =>
    constructor
    · intro ok;cases ok;exact .done _
    · intro ok;cases ok;rfl
  | cons cmd rest ih =>
    constructor
    · intro ok
      obtain ⟨_,step,next⟩ := unpack ok
      exact .next (step_iff.mp step) (ih.mp next)
    · intro ok;cases ok with
      | next first rest => exact repack (step_iff.mpr first) (ih.mpr rest)
end JsProof.Test262.ClassFieldValue

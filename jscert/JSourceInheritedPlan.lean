import JSourceInheritedTest262
import JSourceReadEntry

/-! Value-dependent read continuations. The trace retains every selected
      result, even if it is subsequently discarded by the continuation. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m addr x y t : T}
  {v : Objects.Value} {w e f : Bool} {str word : Text}
  {q : GetRequest} {r : Getter} {p : Expression} {out : E .t_out}
  {d : Option Descriptor}

variable {parent : Option Nat} {desc : Descriptor} {i : Nat}

open JsProof.Test262
open JsProof.Test262.StringExotic (Setup)
open JsProof.Test262.BoxedBrand (Family freshId)
variable {setup : Setup} {k : Objects.Key}
variable {α β : Type} {a : α} {b : β}

abbrev Inherited.Trace := List (Text × Objects.Value)

inductive Inherited.Plan (α : Type) where
  | ret (result : α)
  | read (word : Text) (valid : Text.Valid word) (next : Objects.Value → Plan α)

variable {plan : Inherited.Plan α} {tr : Inherited.Trace}
  {observe : Text → Objects.Value → Prop}

inductive Inherited.Steps (observe : Text → Objects.Value → Prop) :
    Inherited.Plan α → Inherited.Trace → α → Prop where
  | ret (result : α) : Steps observe (.ret result) [] result
  | read {word : Text} {valid : Text.Valid word} {next : Objects.Value → Inherited.Plan α}
      {v : Objects.Value} {tr : Inherited.Trace} {a : α}
      (head : observe word v) (rest : Steps observe (next v) tr a) :
      Steps observe (.read word valid next) ((word,v)::tr) a

def Inherited.Plan.bind (plan : Inherited.Plan α) (k : α → Inherited.Plan β) : Inherited.Plan β :=
  match plan with
  | .ret a => k a
  | .read word valid next => .read word valid fun v => (next v).bind k

theorem Inherited.Steps.bind_iff (k : α → Inherited.Plan β) :
    Inherited.Steps observe (plan.bind k) tr b ↔
      ∃ a left right, tr = left ++ right ∧
        Inherited.Steps observe plan left a ∧ Inherited.Steps observe (k a) right b := by
  induction plan generalizing tr with
  | ret a =>
    constructor
    · intro run; exact ⟨a,[],tr,rfl,.ret a,run⟩
    rintro ⟨x,left,right,rfl,first,last⟩
    cases first
    exact last
  | read key good next ih =>
    rw [Inherited.Plan.bind]
    constructor
    · intro run
      cases run with
      | @read _ _ _ v _ _ first rest =>
        obtain ⟨x,left,right,rfl,step,last⟩ := (ih v).mp rest
        exact ⟨x,_,_,rfl,.read first step,last⟩
    rintro ⟨x,left,right,rfl,steps,last⟩
    cases steps with
    | @read _ _ _ v _ _ first rest =>
      exact .read first ((ih v).mpr ⟨_,_,_,rfl,rest,last⟩)

def Inherited.Plan.run (plan : Inherited.Plan α) (read : Text → Option Objects.Value) :
    Option (Inherited.Trace × α) :=
  match plan with
  | .ret a => some ([],a)
  | .read word _ next => do
    let v ← read word
    let (tr,a) ← (next v).run read
    return ((word,v)::tr,a)

theorem Inherited.Plan.run_iff (read : Text → Option Objects.Value)
    (step : ∀ word, Text.Valid word → ∀ v, observe word v ↔ read word = some v) :
    plan.run read = some (tr,a) ↔ Inherited.Steps observe plan tr a := by
  induction plan generalizing tr with
  | ret x =>
    constructor
    · intro eq
      cases eq
      exact .ret _
    · intro run; cases run; rfl
  | read word valid next ih =>
    rw [Inherited.Plan.run]
    constructor
    · intro eq
      obtain ⟨v,got,tail⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨⟨xs,x⟩,run,result⟩ := Option.bind_eq_some_iff.mp tail
      cases result
      exact .read ((step _ valid _).mpr got) ((ih v).mp run)
    intro proof
    cases proof with
    | @read _ _ _ v _ _ head rest =>
      exact Option.bind_eq_some_iff.mpr ⟨_,(step _ valid _).mp head,
        Option.bind_eq_some_iff.mpr ⟨_,(ih v).mpr rest,rfl⟩⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Inherited.Steps.bind_iff
#print axioms JsProof.JSCert.Source.Inherited.Plan.run_iff

import JSourceInheritedPlan

/-! All paths are finite by construction. The continuation after a read
      is allowed to depend on the object, primitive or symbol observed. -/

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
variable {plan : Inherited.Plan α} {tr : Inherited.Trace}
  {call : Calls BoxedBrand.State} {receiver : Objects.Value}

def Inherited.source (o : Object) (str word : Text) :=
  StringGet.pick (Inherited.descriptor o str word)

def Inherited.profile (setup : Setup) (call : Calls BoxedBrand.State)
    (receiver : Objects.Value) (word : Text) (v : Objects.Value) :=
  Get call setup.after freshId (.string word) receiver 3
    (.normal (Inherited.rename v),setup.after)

theorem Inherited.source_iff (heap : StringGet.Heap st l o str) :
    plan.run (Inherited.source o str) = some (tr,a) ↔
    Inherited.Steps (StringGet.Observes cfg st cx l) plan tr a :=
  Inherited.Plan.run_iff _ fun _ valid _ =>
    (Inherited.observes heap valid).trans StringGet.pick_iff.symm

theorem Inherited.source_total (heap : StringGet.Heap st l o str) (plan : Inherited.Plan α)
    (cfg : Input) (cx : E .t_execution_ctx) :
    ∃ tr a, Inherited.Steps (StringGet.Observes cfg st cx l) plan tr a := by
  induction plan with
  | ret a => exact ⟨_,_,.ret a⟩
  | read word valid next ih =>
    obtain ⟨v,yields⟩ := Inherited.total heap word
    obtain ⟨xs,result,steps⟩ := ih v
    exact ⟨_,_,.read ((Inherited.observes heap valid).mpr yields) steps⟩

theorem Inherited.profile_iff (made : StringExotic.Created setup.text) :
    plan.run (fun word =>
      (StringExotic.read setup.after (.string word)).map Inherited.rename) = some (tr,a) ↔
      Inherited.Steps (Inherited.profile setup call receiver) plan tr a := by
  apply Inherited.Plan.run_iff
  intro word _ v
  obtain ⟨x,eq⟩ := Inherited.test_total made word
  have exists_ := StringExotic.reads eq call receiver
  rw [eq,Option.map_some,Option.some.injEq, Inherited.profile]
  constructor
  · intro observed
    have same := Objects.Completion.normal.inj (Prod.mk.inj (exists_.deterministic observed)).1
    rw [same,Inherited.involution]
  intro same
  rw [← same,Inherited.involution]
  exact exists_

theorem Inherited.step_iff (frame : StringGet.Frame cfg cx setup st l)
    (valid : Text.Valid word) (observed : StringGet.Observes cfg st cx l word v) :
    Inherited.profile setup call receiver word v ↔ Inherited.Comparable setup word := by
  constructor
  · intro seen
    exact (Inherited.paired_iff frame.made frame.heap valid cfg cx call receiver).mp
      ⟨_,seen,by rw [Inherited.involution];exact observed⟩
  intro ok
  exact (Inherited.fidelity frame.made frame.heap valid ok call receiver cfg cx).mpr
    ⟨v,observed,rfl⟩

theorem Inherited.trace_iff (frame : StringGet.Frame cfg cx setup st l)
    (observed : Inherited.Steps (StringGet.Observes cfg st cx l) plan tr a) :
    Inherited.Steps (Inherited.profile setup call receiver) plan tr a ↔
      ∀ event ∈ tr, Inherited.Comparable setup event.1 := by
  induction observed with
  | ret a => exact iff_of_true (.ret a) (by simp)
  | @read word valid next v rest result head tail ih =>
    constructor
    · intro other
      cases other with
      | read test path =>
        intro event mem
        rcases List.mem_cons.mp mem with rfl | inside
        · exact (Inherited.step_iff frame valid head).mp test
        exact ih.mp path _ inside
    intro ok
    exact .read ((Inherited.step_iff frame valid head).mpr (ok _ List.mem_cons_self))
      (ih.mpr (fun event mem => ok event (List.mem_cons_of_mem _ mem)))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Inherited.source_iff
#print axioms JsProof.JSCert.Source.Inherited.source_total
#print axioms JsProof.JSCert.Source.Inherited.profile_iff
#print axioms JsProof.JSCert.Source.Inherited.step_iff
#print axioms JsProof.JSCert.Source.Inherited.trace_iff

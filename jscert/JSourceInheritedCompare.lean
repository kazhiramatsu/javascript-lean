import JSourceInheritedSteps
import JSourceReadProgram

/-! Executable agreement with no equality requirement on the returned
      type. Only the visited trace determines the realm obligations. -/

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

def Inherited.approved (setup : Setup) (word : Text) :=
  decide (StringIndex.own setup.text (StringGet.table setup) (.string word) = none →
    Objects.Key.string word ∉ Inherited.omitted)

theorem Inherited.approved_iff :
    Inherited.approved setup word = true ↔ Inherited.Comparable setup word :=
  decide_eq_true_iff

def Inherited.Plan.compare (plan : Inherited.Plan α) (setup : Setup) :
    Option (Inherited.Trace × α) := do
  if setup.ready && StringGet.writeOK setup then
    let (tr,a) ← plan.run (Inherited.source (StringGet.table setup) setup.text)
    if tr.all (fun event => Inherited.approved setup event.1) then
      return (tr,a)
    else none
  else none

def Inherited.Supported (cfg : Input) (cx : E .t_execution_ctx) (setup : Setup)
    (call : Calls BoxedBrand.State) (receiver : Objects.Value)
    (plan : Inherited.Plan α) (tr : Inherited.Trace) (a : α) :=
  ∃ st l, ∃ frame : StringGet.Frame cfg cx setup st l,
    DataGet.Both cfg (StringGet.entry setup frame.made.valid cx) ∧
    Inherited.Steps (StringGet.Observes cfg st cx l) plan tr a ∧
    Inherited.Steps (Inherited.profile setup call receiver) plan tr a

theorem Inherited.Plan.compare_iff (cfg : Input) (cx : E .t_execution_ctx)
    (call : Calls BoxedBrand.State) (receiver : Objects.Value) :
    plan.compare setup = some (tr,a) ↔
      Inherited.Supported cfg cx setup call receiver plan tr a := by
  have init : (setup.ready && StringGet.writeOK setup) = true ↔
      ∃ st l, StringGet.Frame cfg cx setup st l := by
    rw [StringGet.frame_iff cfg cx,Bool.and_eq_true,StringGet.write_iff]
  rw [Inherited.Plan.compare]
  constructor
  · intro result
    split at result
    next ok =>
      obtain ⟨st,l,frame⟩ := init.mp ok
      obtain ⟨⟨xs,x⟩,run,guard⟩ := Option.bind_eq_some_iff.mp result
      change (if xs.all (fun e => Inherited.approved setup e.1) then
        some (xs,x) else none) = some (tr,a) at guard
      split at guard
      next pass =>
        cases guard
        have source := (Inherited.source_iff (cfg:=cfg) (cx:=cx) frame.heap).mp run
        have entry := StringGet.invoked (p:=setup) cfg cx frame.made.valid
        refine ⟨st,l,frame,⟨entry.1,entry.2⟩,source,(Inherited.trace_iff frame source).mpr ?_⟩
        exact fun _ mem => Inherited.approved_iff.mp (List.all_eq_true.mp pass _ mem)
      cases guard
    cases result
  rintro ⟨st,l,frame,_,source,test⟩
  have visited := (Inherited.trace_iff frame source).mp test
  have good : tr.all (fun e => Inherited.approved setup e.1) = true :=
    List.all_eq_true.mpr fun event mem => Inherited.approved_iff.mpr (visited event mem)
  rw [ite_eq_left (init.mpr ⟨_,_,frame⟩)]
  refine Option.bind_eq_some_iff.mpr ⟨_,(Inherited.source_iff frame.heap).mpr source,?_⟩
  exact ite_eq_left good

theorem Inherited.Supported.unique {other : α} {xs : Inherited.Trace}
    (one : Inherited.Supported cfg cx setup call receiver plan tr a)
    (two : Inherited.Supported cfg cx setup call receiver plan xs other) : tr = xs ∧ a = other :=
  Prod.mk.inj (Option.some.inj
    (((Inherited.Plan.compare_iff cfg cx call receiver).mpr one).symm.trans
      ((Inherited.Plan.compare_iff cfg cx call receiver).mpr two)))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Inherited.approved_iff
#print axioms JsProof.JSCert.Source.Inherited.Plan.compare_iff
#print axioms JsProof.JSCert.Source.Inherited.Supported.unique

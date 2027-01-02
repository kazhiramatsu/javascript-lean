import JSourceInheritedCompare

/-! Executable controls for value-dependent reads. Dropping a mismatched
      value still prevents a common derivation with the same trace. -/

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

def Inherited.sample : Setup := ⟨true,[97,98],none⟩

def Inherited.hidden : Inherited.Plan Objects.Value :=
  .read (Inherited.name "hasOwnProperty") (by simp [Inherited.name,Text.Valid])
    (fun _ => .ret .undef)

def Inherited.branch : Inherited.Plan Objects.Value :=
  (Inherited.Plan.read (Inherited.name "toString") (by simp [Inherited.name,Text.Valid])
    Inherited.Plan.ret).bind fun v =>
      if v = .object 71 then
        .read (Inherited.name "valueOf") (by simp [Inherited.name,Text.Valid]) .ret
      else Inherited.hidden

def Inherited.events : Inherited.Trace :=
  [(Inherited.name "toString",.object 71),(Inherited.name "valueOf",.object 72)]

theorem Inherited.taken (cfg : Input) (cx : E .t_execution_ctx)
    (call : Calls BoxedBrand.State) (receiver : Objects.Value) :
    Inherited.Supported cfg cx Inherited.sample call receiver Inherited.branch
      Inherited.events (.object 72) := by
  apply (Inherited.Plan.compare_iff cfg cx call receiver).mp
  decide +kernel

theorem Inherited.discarded (cfg : Input) (cx : E .t_execution_ctx)
    (call : Calls BoxedBrand.State) (receiver : Objects.Value) :
    (∃ st l, StringGet.Frame cfg cx Inherited.sample st l ∧
      Inherited.Steps (StringGet.Observes cfg st cx l) Inherited.hidden
        [(Inherited.name "hasOwnProperty",.object 62)] .undef ∧
      Inherited.Steps (Inherited.profile Inherited.sample call receiver) Inherited.hidden
        [(Inherited.name "hasOwnProperty",.undef)] .undef) ∧
    (∀ tr v, ¬ Inherited.Supported cfg cx Inherited.sample call receiver Inherited.hidden tr v) := by
  have ready : Inherited.sample.ready = true ∧ StringGet.writeOK Inherited.sample = true :=
    by decide +kernel
  obtain ⟨st,l,frame⟩ := (StringGet.frame_iff (p:=Inherited.sample) cfg cx).mpr
    ⟨ready.1,StringGet.write_iff.mp ready.2⟩
  refine ⟨⟨st,l,frame,(Inherited.source_iff frame.heap).mp ?_,
    (Inherited.profile_iff frame.made).mp ?_⟩,?_⟩
  · decide +kernel
  · decide +kernel
  intro tr v agreed
  have absent : Inherited.hidden.compare Inherited.sample = none := by decide +kernel
  cases absent.symm.trans ((Inherited.Plan.compare_iff cfg cx call receiver).mpr agreed)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Inherited.taken
#print axioms JsProof.JSCert.Source.Inherited.discarded

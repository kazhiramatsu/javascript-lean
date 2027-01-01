import FlowClassCall
import Test262ComputedObserve

/-!
Normal observation of a computed public property. Getter and method
calls become requests to the class machine. The source adapter converts
a missing method execution into TypeError. Both that case and an actual
abrupt completion fail to supply a normal observation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ComputedFlow
open Values Objects WithComputed
open Flow (Plan Runs)

open ClassFlow (ProgramStep machine choose)

def runBody (id r : ObjectId) (arg : Datum) : ProgramStep Datum :=
  Flow.ObjectEffect.normal (ClassFlow.send 1 id r arg) .done

variable {h t : Store} {v : Objects.Value} {id r : ObjectId} {d : Option Descriptor}
  {k : Key} {arg result : Datum}

theorem run_body :
    Runs machine (runBody id r arg) h result t ↔
      applyCode 1 id r arg h = some (.normal result,t) := by
  rw [runBody,Flow.ObjectEffect.normal_iff]
  constructor
  · rintro ⟨a,u,first,last⟩
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp last
    exact (ClassFlow.calls 1 _ _ _).mp first
  · exact fun h => ⟨_,_,(ClassFlow.calls 1 _ _ _).mpr h,.done⟩

def methodCall (id r : ObjectId) : ProgramStep Objects.Value :=
  (runBody id r .undef).bind fun x => .done (.primitive x)

theorem method_call :
    Runs machine (methodCall id r) h v t ↔ calls id (.object r) [] h = (.normal v,t) := by
  rw [methodCall,Runs.bind_iff]
  dsimp only [calls]
  constructor
  · rintro ⟨x,u,ran,last⟩
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp last
    rw [run_body.mp ran]
    rfl
  · cases eq : applyCode 1 id r .undef h with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨c,u⟩ := pair
      cases c with
      | throwValue | typeError => intro bad; cases bad
      | normal x =>
        intro ok
        cases ok
        exact ⟨_,_,run_body.mpr eq,.done⟩

def retrieve (r : ObjectId) : Option Descriptor → ProgramStep Objects.Value
  | none | some (.accessor none ..) => .done .undef
  | some (.data v ..) => .done v
  | some (.accessor (some getter) ..) => methodCall getter r

theorem retrieve_iff :
    Runs machine (retrieve r d) h v t ↔
      readDescriptor calls h (.object r) d = (.normal v,t) := by
  cases d with
  | none => rw [retrieve,Runs.done_iff,readDescriptor,Prod.mk.injEq,Objects.Completion.normal.injEq]
  | some desc =>
    cases desc with
    | data => rw [retrieve,Runs.done_iff,readDescriptor,Prod.mk.injEq,Objects.Completion.normal.injEq]
    | accessor getter =>
      cases getter with
      | none => rw [retrieve,Runs.done_iff,readDescriptor,Prod.mk.injEq,Objects.Completion.normal.injEq]
      | some => exact method_call

def locate {α : Type} (r : ObjectId) (k : Key)
    (f : Option Descriptor → ProgramStep α) : ProgramStep α :=
  ClassFlow.fetch (fun h => search h r k h.nodes.length) fun hit =>
    f (hit.map Found.descriptor)

def read (r : ObjectId) (k : Key) : ProgramStep Objects.Value :=
  locate r k (retrieve r)

theorem read_iff :
    Runs machine (read r k) h v t ↔
      Objects.get calls h r k (.object r) h.nodes.length = some (.normal v,t) := by
  rw [read,locate,ClassFlow.fetch,Runs.read_iff,Objects.get]
  cases search h r k h.nodes.length with
  | none => constructor <;> intro bad <;> cases bad
  | some path => rw [choose,retrieve_iff,Option.map_some,Option.some.injEq]

def asMethod (r : ObjectId) : Objects.Value → ProgramStep Objects.Value
  | .object id => methodCall id r
  | _ => .blocked "expected callable object"

def invoke (r : ObjectId) (k : Key) : ProgramStep Objects.Value :=
  (read r k).bind (asMethod r)

theorem invoke_iff :
    Runs machine (invoke r k) h v t ↔
      applyAccess h r k .invoke = some (.normal v,t) := by
  rw [invoke,Runs.bind_iff,applyAccess]
  constructor
  · rintro ⟨x,u,get,rest⟩
    rw [read_iff.mp get]
    cases x with
    | object i => exact congrArg some (method_call.mp rest)
    | _ => cases rest
  · cases eq : Objects.get calls h r k (.object r) h.nodes.length with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨c,u⟩ := pair
      cases c with
      | throwValue | typeError => intro bad; cases bad
      | normal w =>
        cases w with
        | object i => exact fun ok => ⟨_,_,read_iff.mpr eq,method_call.mpr (Option.some.inj ok)⟩
        | _ => intro bad; cases bad

end JsProof.Test262.Classes.ComputedFlow

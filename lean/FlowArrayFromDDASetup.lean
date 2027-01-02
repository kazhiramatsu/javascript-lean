import Test262HTMLDDAFrom
import FlowArrayFromTarget

/-! Install the branded iterator on the fresh source. Both branches
read the host property, with the host as receiver, before assignment. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAFromComposition
open Flow (Runs)
open Flow.Linear (machine Code effect isolate insist fetch)
open Objects (ObjectId)
open Objects.TypedArrays (Element)
open Objects.Iteration
open HTMLDDAGetMethod (World Trace hostId tag getter initial)
open HTMLDDAIterator (ops call iteratorKey after)
open HTMLDDAFrom
open GeneratorMeta (key)
open TypedArrayFamily (Family Factory Features)

open Flow.OrdinaryAccess (get get_iff set set_iff)
open TypedIntrinsic (dispatch dispatches)

def lookup :=
  get (dispatch getter) hostId (key "IsHTMLDDA") (.object hostId) 1

def assign (id fuel : Nat) (v : Objects.Value) :=
  set (dispatch call) id iteratorKey v (.object id) fuel

def setup : Code World (Objects.Completion Bool) :=
  lookup.bind fun
  | .normal v => .read fun h =>
    let (_,withPrototype) := h.allocate (Objects.Arrays.build (some HTMLDDAGetMethod.root) 0 [])
    let (id,withSource) := withPrototype.allocate plain
    .write withSource (assign id withSource.nodes.length v)
  | _ => .blocked "missing host hook"

theorem lookup_iff {r : Objects.Completion Objects.Value} {h t : World} :
    Runs machine lookup h r t ↔
    Objects.Get getter h hostId (key "IsHTMLDDA") (.object hostId) 1 (r,t) :=
  (get_iff (dispatches getter) _ _ _ _).trans Objects.get_iff.symm

theorem assign_iff {id fuel : Nat} {v : Objects.Value} {r : Objects.Completion Bool} {h t : World} :
    Runs machine (assign id fuel v) h r t ↔
    Objects.Set call h id iteratorKey v (.object id) fuel (r,t) :=
  (set_iff (dispatches call) _ _ _ _ _).trans Objects.set_iff.symm

def Ready := Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start setup initial)
  (Flow.VM.start (.done (.normal true)) assigned)

theorem ready : Ready := by
  rw [Ready,Flow.VM.execution_iff,setup,Runs.bind_iff]
  exact ⟨.normal tag,initial,lookup_iff.mpr HTMLDDAFrom.setup.1,
    .read (.write (assign_iff.mpr HTMLDDAFrom.setup.2.2))⟩

end JsProof.Test262.HTMLDDAFromComposition

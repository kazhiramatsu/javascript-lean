import FlowClassSpeciesResolve

/-! A proxy forwards lookup from its target while retaining the
    original receiver. A getter logs the call before executing its body. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SpeciesScripts.SpeciesFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)

def body (self : V) (args : List V) : Body → ResultCode V
  | .empty => .done (.normal .undef)
  | .pass => .done (.normal (.primitive (.flag true)))
  | .identity => .done (.normal (args.head?.getD .undef))
  | .signal => emit fun h => raises h .harness
  | .add name amount => .read fun h =>
    fetch (increase h name amount) fun t => .write t (.done (.normal .undef))
  | .species => .done (.normal self)
  | .block _ => .blocked "constructor-only layout"

theorem body_effect (self args b h) :
    effect (body self args b) h = runBody h self args b := by
  cases b with
  | add name amount =>
    rw [body,effect,runBody]
    exact Reads.visit fun _ => rfl
  | _ => rfl

def invoke (id : ObjectId) (self : V) (args : List V) : ResultCode V :=
  (resolve id).bind fun
  | none => .done .typeError
  | some fn => .read fun h => fetch (entry fn h.extra.functions) fun b =>
    .write (note h fn self args) (body self args b)

theorem invoke_effect (id self args h) :
    effect (invoke id self args) h = SpeciesScripts.invoke h id self args := by
  rw [invoke,SpeciesScripts.invoke]
  apply (resolved id h).then_do
  intro i
  cases i with
  | none => rfl
  | some fn =>
    rw [effect]
    dsimp only [invokeDirect]
    exact Reads.visit fun b => body_effect self args b _

def read (self : V) : Option Descriptor → ResultCode V
  | none | some (.accessor none ..) => .done (.normal .undef)
  | some (.data v ..) => .done (.normal v)
  | some (.accessor (some fn) ..) => invoke fn self []

theorem read_effect (self d h) : effect (read self d) h = SpeciesScripts.read h self d := by
  cases d with
  | none => rfl
  | some d =>
    cases d with
    | data => rfl
    | accessor g =>
      cases g with
      | none => rfl
      | some fn => exact invoke_effect fn self [] h

def load (id : ObjectId) (key : Key) : ResultCode V :=
  (resolve id).bind fun
  | none => .done .typeError
  | some base => .read fun h => fetch (search h base key h.nodes.length) fun hit =>
    read (.object id) (hit.map Found.descriptor)

theorem load_effect (id key h) : effect (load id key) h = SpeciesScripts.get h id key := by
  rw [load,SpeciesScripts.get]
  apply (resolved id h).then_do
  intro i
  cases i with
  | none => rfl
  | some base =>
    rw [effect]
    exact Reads.visit fun hit => read_effect _ (hit.map Found.descriptor) h

theorem original_receiver {id g owner base k setter en conf h out t}
    (alive : SpeciesScripts.resolve h id = some (some base))
    (found : search h base k h.nodes.length =
      some (some ⟨owner,.accessor (some g) setter en conf⟩)) :
    Runs machine (load id k) h out t ↔ Runs machine (invoke g (.object id) []) h out t := by
  rw [Flow.Linear.runs_iff,Flow.Linear.runs_iff,load_effect,invoke_effect,forwarded_getter alive found]

end JsProof.Test262.SpeciesScripts.SpeciesFlow

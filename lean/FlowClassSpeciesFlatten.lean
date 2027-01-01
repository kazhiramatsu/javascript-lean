import FlowClassSpeciesWalk

/-! flatMap calls the mapper once per present source element before
    inspecting its result. Inner arrays are copied without calling it again. -/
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
open Flow.ObjectEffect (next chain)
open Flow.Effect (Implements)

def expand (dest : ObjectId) : Accept := fun pos i x =>
  match x with
  | .object item => next (brand item) fun array =>
    if array then next (measure item) fun len => bounded (place dest) item pos len
    else place dest pos i x
  | _ => place dest pos i x

theorem expanded (dest) : Places (expand dest) (SpeciesScripts.expand dest) := by
  intro pos i x
  cases x with
  | object item =>
    intro h a t
    dsimp only [expand,SpeciesScripts.expand]
    refine chain
      (g := fun yes u => if yes then (SpeciesScripts.measure u item).bind fun result =>
        Outcome.bind result fun n w => SpeciesScripts.bounded (SpeciesScripts.place dest) item w pos n
        else SpeciesScripts.place dest u pos i (.object item))
      (models.isArray item) ?_
    intro yes
    cases yes with
    | true => exact chain (measured item) fun n => bounded_iff (placed dest) item pos n
    | false => exact placed dest pos i (.object item)
  | primitive d => exact placed dest pos i (.primitive d)
  | symbol j => exact placed dest pos i (.symbol j)

def mapper (src dest : ObjectId) : Option V → Accept
  | none => expand dest
  | some cb => fun pos i x =>
    next (callback ⟨cb,.undef,[x,index i,.object src]⟩) (expand dest pos i)

theorem mapped (src dest cb) : Places (mapper src dest cb) (SpeciesScripts.mapper src dest cb) := by
  cases cb with
  | none => exact expanded dest
  | some fn =>
    intro pos i x
    exact chain (hooks_ok.invoke ⟨fn,.undef,[x,index i,.object src]⟩) fun y => expanded dest pos i y

def afterLength (src : ObjectId) (cb : Option V) (len : Nat) : ResultCode V :=
  .read fun h =>
    if cb.any (fun fn => !callable h fn) then .done .typeError else
    next (allocate src 0) fun dest =>
      Flow.Coercion.transform (bounded (mapper src dest cb) src 0 len)
        (Outcome.map fun _ => Objects.Value.object dest)

def flatten (src : ObjectId) (cb : Option V) : ResultCode V :=
  next (measure src) (afterLength src cb)

theorem flatten_iff (src cb) :
    Implements machine (flatten src cb) (fun h => SpeciesScripts.flatten h src cb) := by
  intro h out t
  refine chain
    (k := afterLength src cb)
    (g := fun len u => if cb.any (fun f => !callable u f) then some (.typeError,u)
      else (ops.allocate u src 0).bind fun created =>
        Outcome.bind created fun dest w =>
          (SpeciesScripts.bounded (SpeciesScripts.mapper src dest cb) src w 0 len).map
            (Outcome.map fun _ => Objects.Value.object dest))
    (measured src) ?_
  intro len u a w
  dsimp only [afterLength]
  rw [Runs.read_iff]
  cases cb.any (fun f => !callable u f) with
  | true => exact Implements.done _
  | false =>
    exact chain (hooks_ok.allocate src 0) fun dest =>
      Flow.ObjectEffect.map (bounded_iff (mapped src dest cb) src 0 len)
        (Outcome.map fun _ => Objects.Value.object dest)

theorem flattens {h src cb out t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (flatten src cb) h)
      (Flow.VM.start (.done out) t) ↔ Flattens h src cb (out,t) :=
  (Flow.Effect.Implements.trace (flatten_iff src cb)).trans SpeciesScripts.flatten_iff

end JsProof.Test262.SpeciesScripts.SpeciesFlow

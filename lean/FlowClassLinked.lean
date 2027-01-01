import FlowClassLayout
import FlowClassLinearScope

/-! The class creation fragment that precedes any user-defined call.
    It has no requests, so the same layout and heap are available
    through both the general class machine and a linear subprogram. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.Linked
open Objects (Object ObjectId Descriptor)
open Flow.Linear (effect fetch emit sequence)

def make (o : Object) : Flow.Linear.Code Store ObjectId := emit (fun h => h.allocate o)

def defineAt (i : ObjectId) (name : String) (desc : Descriptor) : Flow.Linear.Code Store Unit :=
  .read fun h =>
  fetch (h.node i) fun o =>
  fetch (nameKey name) fun k =>
    .write (h.setNode i (o.put k desc)) (.done ())

theorem define_effect (i name desc h) :
    effect (defineAt i name desc) h = (define h i name desc).map (fun t => ((),t)) := by
  rw [defineAt,effect,define]
  cases h.node i <;> cases nameKey name <;> rfl

def link (parent : Option Installed) : Flow.Linear.Code Store Layout :=
  (make {prototype := parent.map Installed.ctor}).bind fun ctor =>
  (make {prototype := parent.map Installed.proto}).bind fun proto =>
  (defineAt ctor "prototype" (.data (.object proto) false false false)).bind fun _ =>
  (defineAt proto "constructor" (.data (.object ctor) true false true)).bind fun _ =>
    .done (Layout.start ctor proto)

theorem link_effect (parent h) : effect (link parent) h = links h parent := by
  unfold link links
  rw [sequence,make,Flow.Linear.emit_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,make,Flow.Linear.emit_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,define_effect]
  generalize define _ _ "prototype" _ = first
  cases first with
  | none => rfl
  | some t =>
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,define_effect]
    generalize define t _ "constructor" _ = second
    cases second <;> rfl

theorem connected {parent h layout t} :
    Flow.Runs Flow.Linear.machine (link parent) h layout t ↔
      Flow.Runs ClassFlow.machine (ClassFlow.connect parent) h layout t := by
  rw [Flow.Linear.runs_iff,link_effect]
  exact (ClassFlow.connect_iff parent).symm

end JsProof.Test262.Classes.Linked

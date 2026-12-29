import Test262GeneratorResourceScope
import ObjectGeneratorValidate

/-!
A valid generator resumes on demand. A third or later next observes
the completed generator and cannot reacquire or discharge a resource.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorResource
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Generator.Scope (Boundary Saved)
open ModuleResource (Mode ops)
open Resources (Entry Invocation)

open Objects.Generator (Phase Located Slots Resumed)
structure Sync where
  phase : Phase
  fr : Frame

def iterator := 3

def next (assigned : Bool) : Generator.Steps Unit Unit Sync Bool where
  slot s i := if i = iterator then .present () s.phase () else .noState
  done s _ := some (.normal true,s)
  start s g :=
    match g.phase with
    | .suspendedStart => do
      let fr ← capture .sync s.fr
      let fr ← suspend .suspendYield fr
      return (.normal false,⟨.suspendedYield,fr⟩)
    | .suspendedYield => do
      let fr ← leave .sync assigned s.fr
      return (.normal true,⟨.completed,fr⟩)
    | _ => none

def pull (v : Bool) (s : Sync) :=
  Generator.resume (next v) s () (.object iterator)

def expect (done : Bool) : Object :=
  {properties:=[(key "value",.fresh .undef),(key "done",.fresh (flag done))]}

def sync (b v : Bool) : Option (Bool × Sync) := do
  let fr ← snapshot (initial .sync b)
  let (.normal _,s) ← pull v ⟨.suspendedStart,fr⟩ | none
  let fr ← snapshot s.fr
  let (.normal done,t) ← pull v {s with fr} | none
  let some (.data (.primitive (.flag seen)) _ _ _) := (expect done).own (key "done") | none
  return (seen,{t with fr:=← snapshot t.fr})

def startSync (b : Bool) : Sync := ⟨.suspendedStart,{initial .sync b with marks:=[b]}⟩
def pausedSync (b : Bool) : Sync := ⟨.suspendedYield,live .sync b [b]⟩
def observedSync (b : Bool) : Sync := ⟨.suspendedYield,live .sync b [b,b]⟩
def stoppedSync (b v : Bool) : Sync := ⟨.completed,final .sync v [b,b]⟩
def finishedSync (b v : Bool) : Sync := ⟨.completed,final .sync v [b,b,v]⟩

theorem yielded (v b : Bool) :
    Resumed (next v) (startSync b) () (.object iterator) (.normal false,pausedSync b) :=
  Generator.resume_iff.mp rfl

theorem closed (v b : Bool) :
    Resumed (next v) (observedSync b) () (.object iterator) (.normal true,stoppedSync b v) :=
  Generator.resume_iff.mp rfl

theorem done (fr : Frame) (v : Bool) :
    Resumed (next v) ⟨.completed,fr⟩ () (.object iterator) (.normal true,⟨.completed,fr⟩) :=
  Generator.resume_iff.mp rfl

theorem synchronous (v b : Bool) : sync b v = some (true,finishedSync b v) := rfl

end JsProof.Test262.GeneratorResource

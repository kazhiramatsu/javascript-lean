import Test262WithCaptureControl

/-!
With-body effects survive abrupt exit. A variable initializer resolves its target before delete, while the outer binding remains untouched. Nullish inputs throw before evaluating any part of the body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithCapture
open Objects
open WithEval (environment globalScope)
open GeneratorMeta (key flag unpack repack)

def removeLink (chain : Chain) : WithEval.RHS Memory := fun h => do
  let (.object id,t) ← WithEval.fetch (ctx "obj") chain globalScope h | none
  let (.normal gone,u) ← Test262.Properties.delete t id (key "test262id") | none
  pure (flag gone,u)

def objectState (v : V) :=
  make [variableSlot "obj" (.object 1),variableSlot "test262id" .undef] [data "test262id" v]

def deletedState :=
  make [variableSlot "obj" (.object 1),variableSlot "test262id" .undef] []

def reassign := under (.object 1) (write "test262id" environment removeLink true)

theorem deleted (v) :
    removeLink [environment,globalScope] (objectState v).heap =
      some (flag true,deletedState.heap) :=
  rfl

theorem same_reference (v) :
    WithEval.Assigned (ctx "test262id") [environment,globalScope] environment
      (removeLink [environment,globalScope]) (objectState v).heap (flag true)
      (objectState (flag true)).heap :=
  ⟨_,_,Compound.Env.resolve_iff.mp rfl,deleted v,rfl⟩

theorem reassign_after_delete (v) :
    reassign (objectState v) = some (.normal (some .undef),objectState (flag true)) ∧
    load "test262id" globalScope (objectState (flag true)) =
      some (.undef,(objectState (flag true)).heap) :=
  ⟨rfl,rfl⟩

theorem strict_deleted :
    Compound.Env.write (WithEval.context Memory "test262id" true) deletedState.heap
      environment (flag true) = some (.throwValue referenceError,deletedState.heap) := rfl

def changes (before old : V) :=
  make [variableSlot "a" before,variableSlot "o" (.object 1)] [data "a" old]

def throwAfter (next payload : V) (tail : Action) : Action :=
  under (.object 1) (BlockAbrupt.follow (write "a" environment (constant next))
    (BlockAbrupt.follow (TryFlow.raise payload) tail))

theorem interrupted (before old next payload : V) (tail : Action) :
    throwAfter next payload tail (changes before old) =
      some (.thrown payload,changes before next) := rfl

def caught (next payload skipped : V) : Action :=
  TryFlow.run .undef (throwAfter next payload (write "a" environment (constant skipped)))
    (some (fun _ => TryFlow.empty)) none

theorem effects_survive (before old next payload skipped : V) :
    caught next payload skipped (changes before old) =
      some (.normal (some .undef),changes before next) := rfl

def missing : Action := fun s => do
  let (.normal none,t) ← Compound.Env.resolve (ctx "foo") s.heap s.chain | none
  let (.throwValue err,u) ← Compound.Env.read (ctx "foo") t none | none
  pure (.thrown err,⟨s.chain,u⟩)

def ensure (tag : V) : TryFlow.Handler State V := fun e s => do
  guard (e = tag)
  pure (.normal (some .undef),s)

def mustThrow (tag : V) (first second : Action) :=
  TryFlow.run .undef (BlockAbrupt.follow first second) (some (ensure tag)) none

theorem skips {tag first s t} (abrupt : first s = some (TryFlow.Result.thrown tag,t))
    (tail : Action) :
    mustThrow tag first tail s = some (.normal (some .undef),t) := by
  apply TryFlow.run_iff.mpr
  apply TryFlow.caught (e := .normal (some .undef))
    (BlockAbrupt.threw abrupt tail)
  exact repack (x := ()) (by simp [guard]) rfl

def assigned (v : V) := make [variableSlot "o" (.object 1)] [data "foo" v]

def outside (next : V) (s : State) : Option State := do
  let t ← normal (under (.object 1) (write "foo" environment (constant next))) s
  normal (mustThrow referenceError missing (TryFlow.raise (.object 12))) t

theorem no_leak (old next) :
    outside next (assigned old) = some (assigned next) := rfl

def absent : State := make [] []

def success := some (TryFlow.Result.normal (some Objects.Value.undef),absent)

theorem nullish_bypass (body tail : Action) :
    mustThrow badObject (under .undef body) tail absent = success ∧
    mustThrow badObject (under (.primitive .null) body) tail absent = success :=
  ⟨skips (nullish ..).2 _,skips (nullish ..).1 _⟩


def boxed (v old next : V) :=
  normal (under v (write "foo" globalScope (constant next)))
    (make [variableSlot "o" v,variableSlot "foo" old] [])

end JsProof.Test262.WithCapture

import Test262WithCaptureClosure
import Test262WithCaptureMutation
import Test262ScopeEvalInstantiation

/-!
The comma expression is evaluated before extending the lexical environment. A direct eval initializes x in the caller. The closure made by the body retains the object record after the outer lexical environment has been restored.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WithCapture
open Objects
open WithEval (environment globalScope)
open GeneratorMeta (key unpack repack)

def before (next : V) : Option State := do
  let s := make [variableSlot "o" (.object 1),variableSlot "f" .undef,
    variableSlot "foo" .undef] []
  let t ← normal (close "f" "foo" globalScope) s
  normal (under (.object 1) (write "foo" globalScope (constant next) true)) t

def inside (old next : V) : Option State := do
  let s := make [variableSlot "o" (.object 1),variableSlot "f" .undef] [data "prop" old]
  let t ← normal (under (.object 1)
    (write "f" globalScope (capture "f" "prop" environment))) s
  let (.object id,h) ← load "o" globalScope t | none
  let (.normal true,u) ← Objects.set (ctx "prop").calls h id (key "prop") next (.object id)
    h.nodes.length | none
  pure ⟨t.chain,u⟩

theorem global_after (v : V) :
    ∃ t, before v = some t ∧ t.chain = [globalScope] ∧ call "f" t = some (v,t.heap) :=
  ⟨_,rfl,rfl,rfl⟩

theorem property_after (v w : V) :
    ∃ t, inside v w = some t ∧ t.chain = [globalScope] ∧ call "f" t = some (w,t.heap) :=
  ⟨_,rfl,rfl,rfl⟩

def nestedAssignment (chain : Chain) : WithEval.RHS Memory :=
  WithEval.assign (ctx "probeBody") chain globalScope
    (capture "probeBody" "x" environment chain)

def body (v : V) : Action := under (.object 1) (BlockAbrupt.follow
  (write "x" environment (constant v) true)
  (write "_" globalScope nestedAssignment true))

def closes (old next outer : V) : Option State := do
  let s := make [variableSlot "probeBody" .undef,variableSlot "x" .undef,
    variableSlot "_" .undef] [data "x" old]
  let t ← normal (body next) s
  normal (write "x" globalScope (constant outer) true) t

theorem closed (v w z : V) :
    ∃ t, closes v w z = some t ∧ t.chain = [globalScope] ∧
      call "probeBody" t = some (w,t.heap) ∧ load "x" globalScope t = some (z,t.heap) ∧
      load "_" globalScope t = load "probeBody" globalScope t := ⟨_,rfl,rfl,rfl,rfl,rfl⟩

def openStart (outer field : V) :=
  make [variableSlot "x" outer,variableSlot "objectRecord" (.object 1),
    variableSlot "probeBefore" .undef,variableSlot "probeExpr" .undef,
    variableSlot "probeBody" .undef,variableSlot "_" .undef] [data "x" field]

def opens (outer field evaluated next : V) : Option State := do
  let s ← normal (close "probeBefore" "x" globalScope) (openStart outer field)
  guard (ScopeEval.instantiate false [[]] "x" = .caller)
  let t ← normal (write "x" globalScope (constant evaluated) true) s
  let u ← normal (close "probeExpr" "x" globalScope) t
  let (.object 1,h) ← load "objectRecord" globalScope u | none
  normal (body next) ⟨u.chain,h⟩

theorem opened (v w y z : V) :
    ∃ t, opens v w y z = some t ∧ t.chain = [globalScope] ∧
      call "probeBefore" t = some (y,t.heap) ∧ call "probeExpr" t = some (y,t.heap) ∧
      call "probeBody" t = some (z,t.heap) ∧
      load "_" globalScope t = load "probeBody" globalScope t :=
  ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.WithCapture

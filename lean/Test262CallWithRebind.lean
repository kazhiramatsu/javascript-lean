import Test262CallWithCapture

/-!
The first attempt to delete a declared global fails. Replacing the object in that slot only changes the binding for subsequent with statements. When a later initializer replaces the global function, the old and new closures have different identities and retain different environment records.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallWith
open Objects (Heap Object ObjectId Descriptor)
open GeneratorMeta (V flag key ascii num str fn unpack repack)
open WithCapture (Memory Store Record Chain Action data variableSlot ctx write load normal
  assign returning constant capture under close)
open WithEval (globalScope environment)
open BlockAbrupt (follow)
open FunctionResolution (string)
open Values (Text)

namespace Captured

/-- The accepted do body is a lone variable initializer. Its only
normal value is empty, and the literal condition is zero. -/
def doOnce (body : Action) : Action := fun s => do
  let (.normal none,t) ← body s | none
  pure (.normal (some .undef),t)

def breakNow : Action := fun s => some (.stop none none,s)

/-- Literal while(1) with an unconditional, unlabelled break after the
initializer. The loop consumes exactly the corresponding completion. -/
def whileBreak (body : Action) : Action := fun s => do
  let (.stop none none,t) ← follow body breakNow s | none
  pure (.normal (some .undef),t)

theorem single {body : Action} {s t} (empty : body s = some (.normal none,t)) :
    doOnce body s = some (.normal (some .undef),t) ∧
    whileBreak body s = some (.normal (some .undef),t) :=
  ⟨repack empty rfl,repack (BlockAbrupt.follow_iff.mpr
    (.more (q := .stop none none) (u := t) empty rfl)) rfl⟩

def changed (x y z : V) : Option Machine := do
  let s ← normal (underGlobal (doOnce captureA)) (fresh x y)
  let t ← failedDelete s
  let u ← replaceObject [data "a" z] t
  normal (underGlobal destination) u

theorem distinct (x y z : V) :
    ∃ s, changed x y z = some s ∧ read s.heap 0 "__obj" = some (.object 3) ∧
      read s.heap 1 "a" = some y ∧ read s.heap 3 "a" = some z ∧
      code s = some ([environment,globalScope],y) ∧ getResult s = some y ∧
      s.chain = [globalScope] := ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def replace (x y z : V) : Option V := do getResult (← changed x y z)

theorem retain (x y z : V) : replace x y z = some y := by
  obtain ⟨_,changed,_,_,_,_,value,_⟩ := distinct x y z
  exact repack changed value

def prior (x b y : V) :=
  WithCapture.make (variableSlot "b" b :: globals x) [data "a" y]

def firstVersion (x b y : V) : Option Machine := do
  let s := prior x b y
  let (.primitive .undef,h) ← load "__func" globalScope s | none
  let t ← normal (underGlobal (whileBreak captureA)) ⟨s.chain,h⟩
  failedDelete t

def secondVersion (s : Machine) (z w : V) : Option Machine := do
  let t ← replaceObject [data "a" z,data "b" w] s
  let u ← normal (underGlobal (close "__func" "b" (.object 3 true))) t
  failedDelete u

theorem fresh_bindings (x b y z w : V) :
    ∃ s t, firstVersion x b y = some s ∧ secondVersion s z w = some t ∧
      code s = some ([environment,globalScope],y) ∧
      code t = some ([.object 3 true,globalScope],w) ∧
      read s.heap 0 "__func" = some (.object 2) ∧
      read t.heap 0 "__func" = some (.object 4) ∧
      (WithCapture.Closure.mk "a" [environment,globalScope] environment).run t.heap =
        some (y,t.heap) :=
  ⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def twice (x b y z w a c : V) : Option (List V) := do
  let s ← firstVersion x b y
  let (p,h) ← WithCapture.call "__func" s
  let t ← secondVersion ⟨s.chain,h⟩ z w
  let (q,u) ← WithCapture.call "__func" t
  let (id,v) := u.allocate {properties := [data "a" a,data "b" c]}
  let captureResult : Action := fun m => do
    let (value,h) ← WithCapture.call "__func" m
    pure (.normal (some value),⟨m.chain,h⟩)
  let (.normal (some r),_) ← under (.object id) captureResult ⟨t.chain,v⟩ | none
  pure [str "undefined",p,q,r]

theorem third_ignored (x b y z w a c : V) :
    twice x b y z w a c = some [str "undefined",y,w,w] := rfl

end Captured

end JsProof.Test262.CallWith

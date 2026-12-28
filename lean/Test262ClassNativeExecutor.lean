import Test262ClassNativeView
import Test262AsyncPromiseCapabilityConstructor

/-!
A successful Promise subclass construction invokes its executor
synchronously with two native resolving functions from one capability.
The slot identifier lives in a separate promise store. The receiver
identity and the callback identity stay in the class heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassNative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Classes (Installed Memory)
open Heritage (World Builtin Arg Body Fault Input Birth)
open TypedArrays (Element Fixed)

namespace Promise
open AsyncPromiseCapability (Resolver Capability)

structure Invocation where
  promise : ObjectId
  executor : ObjectId
  destination : Nat
  called : Bool
  arguments : List Resolver

def init : AsyncPromiseCapability.State := {}
def token := init.world.fresh
def native := AsyncPromiseCapability.native token

def construct (i : ObjectId) :=
  (AsyncPromiseCapability.construct (.subclass (.object i))).run init

def enter (i fn : ObjectId) (c : Capability) : Option Invocation := do
  let .promise slot := c.result | none
  return ⟨i,fn,slot,true,[c.resolve,c.reject]⟩

def invoke (i fn : ObjectId) : Option Invocation := do
  let move ← construct i
  enter i fn move.result

def tag (r : Option Resolver) : Text :=
  if r.isSome then GeneratorMeta.ascii "function" else GeneratorMeta.ascii "undefined"

def checks (p : Executor) (r : Invocation) : Bool :=
  r.called && decide (r.arguments.length = p.count) &&
    decide (tag r.arguments.head? = p.resolveTag) && decide (tag r.arguments.tail.head? = p.rejectTag)

def Actual (i fn : ObjectId) (r : Invocation) :=
  ∃ result, construct i = some result ∧ result.result = native ∧
    result.final.world.tasks.lookup token.dest = some (.pending []) ∧
    enter i fn result.result = some r ∧ r.promise = i ∧ r.executor = fn ∧
    r.destination = token.dest ∧ r.called = true ∧
    r.arguments = [.native token false,.native token true]

theorem actual (i fn : ObjectId) :
    ∃ r, invoke i fn = some r ∧ Actual i fn r := by
  exact ⟨_,rfl,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem callable (i : ObjectId) (reject : Bool) :
    ∃ move, construct i = some move ∧
      ∃ call, ((Resolver.native token reject).invoke (.scalar .undef)).run move.final = some call ∧
        call.result = .normal () := by
  cases reject <;> exact ⟨_,rfl,_,rfl,rfl⟩

theorem distinct : native.resolve ≠ native.reject := by
  intro equal
  cases equal

theorem checked {p : Executor} {r : Invocation} {i fn} (ok : invoke i fn = some r)
    (seen : checks p r = true) :
    Actual i fn r ∧ p.count = 2 ∧ p.resolveTag = GeneratorMeta.ascii "function" ∧
      p.rejectTag = GeneratorMeta.ascii "function" := by
  obtain ⟨_,iss,a⟩ := actual i fn
  cases Option.some.inj (iss.symm.trans ok)
  obtain ⟨first,b⟩ := Bool.and_eq_true_iff.mp seen
  obtain ⟨first,v⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨_,len⟩ := Bool.and_eq_true_iff.mp first
  have args := a
  obtain ⟨_,_,_,_,_,_,_,_,_,list⟩ := args
  rw [list] at b v len
  exact ⟨a,(of_decide_eq_true len).symm,(of_decide_eq_true v).symm,(of_decide_eq_true b).symm⟩

end Promise

def promise (p : Executor) : Option Unit := do
  let w ← prepare "Promise" p.name .promise
  let t ← absent w p.name
  let (i,.pending fn,_) ← create t p.name (.executor false) | none
  let r ← Promise.invoke i fn
  guard (Promise.checks p r)

def Promised (p : Executor) :=
  ∃ w t i fn u r, prepare "Promise" p.name .promise = some w ∧
    Absent w p.name t ∧
    Built t p.name (.executor false) i (.pending fn) u ∧ Promise.Actual i fn r ∧
    p.count = 2 ∧ p.resolveTag = GeneratorMeta.ascii "function" ∧
    p.rejectTag = GeneratorMeta.ascii "function"

theorem promised {p : Executor} (ok : promise p = some ()) : Promised p := by
  obtain ⟨_,prep,more⟩ := unpack ok
  obtain ⟨_,abrupt,more⟩ := unpack more
  obtain ⟨⟨_,kind,_⟩,made,more⟩ := unpack more
  cases kind <;> try cases more
  obtain ⟨_,called,done⟩ := unpack more
  exact ⟨_,_,_,_,_,_,prep,rejected abrupt,created made,Promise.checked called (guarded done)⟩
end JsProof.Test262.ClassNative

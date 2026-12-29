import Test262AsyncAtomicDeadlineMemory
import Test262FunctionInstanceRealm

/-!
A pristine Promise constructor, the inherited instance method and the two objects allocated by waitAsync. Only properties used in these reads are projected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicDeadline
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (Query Response Probe Environment Responds respond respond_iff admitted
  gate area fmt inspected Good good_iff)

open AtomicNotify (Effect Waiter)
open AsyncAtomicImmediate (Work Ledger Job reserved arrayResult unitResult failedResult entry
  sequence Pending listen Ready During Collected collect shift Assertion Verified asserted
  asserted_iff ResultLog signal Delivered)

open AsyncAtomicNotify (WaitState Woken sleeper add signals notifiedText notifiedValue
  fulfilled deliver direct Single Prototypes Exposed Present allocate)

open Objects (Object ObjectId)
open FunctionInstance (Store Extra delegate method hook resolves primary)
open DescriptorScripts (prototypeKey root)

def promisePrototype : ObjectId := 8
def constructorId : ObjectId := 9

def prototypes : Prototypes := ⟨promisePrototype, root⟩

def setup : Store :=
  let base := FunctionInstance.initial
  let proto : Object := {prototype := some root}
  let ctor : Object := {prototype := some FunctionGate.proto}
  let f := ctor.put prototypeKey (.data (.object promisePrototype) false false false)
  ⟨base.nodes ++ [proto,f],
    {base.extra with roles := (constructorId,.intrinsic) :: base.extra.roles}⟩

def exposed := (allocate prototypes 0 setup).1
def realm := (allocate prototypes 0 setup).2

theorem present : Present prototypes realm exposed ∧
    exposed.capability = 0 ∧ setup.node exposed.promise = none :=
  ⟨(AsyncAtomicNotify.allocated prototypes 0 setup).1,rfl,rfl⟩

/-- Function.prototype[Symbol.hasInstance] is inherited by Promise.
The promise and the ordinary result record are distinct objects. -/
theorem inherited :
    resolves realm constructorId hook method = some realm ∧
    Objects.HasInstance.ResultOf primary realm (.object constructorId)
      (.object exposed.promise) (.normal true,realm) ∧
    delegate realm constructorId (.object exposed.promise) = some (.normal true,realm) ∧
    delegate realm constructorId (.object exposed.result) = some (.normal false,realm) :=
  ⟨rfl,Objects.HasInstance.run_iff.mp rfl,rfl,rfl⟩

theorem prototype (boxing : Objects.Boxing.Realm Extra) :
    FunctionInstance.read realm constructorId prototypeKey =
      some (.normal (.object promisePrototype),realm) ∧
    Objects.Lineage.objectGet boxing realm (.object exposed.promise) =
      some (.normal (.object promisePrototype),realm) :=
  ⟨rfl,rfl⟩

theorem destructured :
    FunctionInstance.read realm exposed.result AtomicImmediate.asyncKey =
      some (.normal (.primitive (.flag true)),realm) ∧
    FunctionInstance.read realm exposed.result AtomicImmediate.valueKey =
      some (.normal (.object exposed.promise),realm) :=
  ⟨rfl,rfl⟩

end JsProof.Test262.AsyncAtomicDeadline

import ObjectDateCallNow
import Test262DynamicFunctionCreate
import Test262OperatorBoxesLex

/-!
An empty dynamic function compiles only when permitted by the host. The two Date constructor forms allocate a slot containing the supplied current millisecond reading or the epoch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorBoxesDynamic
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open GeneratorMeta (V)
open Dates.CallNow (Reading)
open Test262.DynamicFunction (Host Builder Trace)

def source : Objects.DynamicFunction.Source := ⟨[],[]⟩
def builder : Builder := ⟨.construct,[]⟩
def before : Trace := ⟨[],[]⟩
def code : Test262.DynamicFunction.Code := ⟨[],.implicit⟩
def allow (src : Objects.DynamicFunction.Source) := src.parameters.isEmpty && src.body.isEmpty

theorem permitted {host : Host} (yes : host source = true) :
    Test262.DynamicFunction.construct host before builder =
      some (.created code,before) := by
  have e : Test262.DynamicFunction.finish host .construct source = some (.created code) := by
    rw [Test262.DynamicFunction.finish,yes]
    rfl
  change (do
    let result ← Test262.DynamicFunction.finish host .construct source
    pure (result,before)) = _
  rw [e]
  rfl

theorem blocked {host : Host} (no : host source = false) :
    Test262.DynamicFunction.construct host before builder = some (.denied,before) := by
  change (do
    let result ← Test262.DynamicFunction.finish host .construct source
    pure (result,before)) = _
  rw [Test262.DynamicFunction.host_first _ no]
  rfl

theorem created :
    Test262.DynamicFunction.Created before builder (.created code) before ∧
    (Test262.DynamicFunction.install code).node Test262.DynamicFunction.dynamicId =
      some (Test262.DynamicFunction.dynamicNode code) :=
  ⟨Test262.DynamicFunction.construct_iff.mp (permitted rfl),
   Test262.DynamicFunction.installed code⟩

def dates : Dates.World Unit := ⟨⟨[{}, {prototype := some 0}],()⟩,fun _ => none⟩

def stamp (clock : Reading) (epoch : Bool) : Dates.Epoch :=
  if epoch then .clip 0 else .finite clock.milliseconds

def object : Object := {prototype := some 1}

def made (clock : Reading) (epoch : Bool) : Dates.World Unit :=
  dates.push object (some (stamp clock epoch))

theorem fresh (clock epoch) :
    let i := dates.heap.nodes.length
    let t := made clock epoch
    dates.heap.node i = none ∧ t.heap.node i = some object ∧
    t.internal i = some (stamp clock epoch) ∧ dates.extendsHeap t ∧
    (stamp clock epoch).Valid := by
  obtain ⟨a,b,c,d⟩ := Dates.World.pushed dates object (some (stamp clock epoch))
  refine ⟨a,b,c,d,?_⟩
  cases epoch
  · exact clock.valid
  · exact Dates.Epoch.clipped 0

def zero : Reading := ⟨0,by unfold Dates.Epoch.Valid Dates.limit; decide⟩

end JsProof.Test262.OperatorBoxesDynamic

import Test262TemporalEraValidationConsequence
import Test262TemporalInstance

/-!
Use the calling realm's constructor and read its prototype in
the resulting heap. OrdinaryHasInstance must find that prototype
at the first hop without needing to invoke any accessor.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalEraValidation
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil EraValidation
open TemporalTypes (TypeErrorInfo Fault)
open TemporalInvalid (Realm Site)
open GeneratorMeta (ascii key str)
open TemporalLunarDelta (numeric present allRead)
open Objects.Intl hiding Request
open TemporalTypes (Global Caught)
open TemporalMonthBound (LiteralObject literal)
open TemporalMonthCap (Allocated Dense allocate)
open TemporalLunarDelta (Preserves)

variable {g : Scenario} {a : Row} {p : Program} {f : Fault}
variable {q : Request} {v : Payload} {yes : Bool}
variable {S : Type} {w u t : World S} {r : Realm} {e : TypeErrorInfo} {i j n : Nat}

def Live (r : Realm) (e : TypeErrorInfo) (g : Scenario) (w : World S) :=
  Global r e (site g) w ∧ r.calls r.ctor = true

theorem Live.keep (live : Live r e g w) (ex : w.extendsHeap t) : Live r e g t :=
  ⟨live.1.preserved ex,live.2⟩

open TemporalInvalid.Example in
theorem possible (g : Scenario) : ∃ r e, ∃ w : World Unit, Live r e g w := by
  let s := site g
  obtain ⟨_,node,_,pres⟩ := World.push_state (world s) (box "constructor" 9) none
  obtain ⟨_,_,_,later⟩ := World.push_state ((world s).push (box "constructor" 9) none) {} none
  refine ⟨realm,⟨8,9⟩,_,⟨(live s).preserved (World.append pres later),?_,by decide⟩,rfl⟩
  exact ⟨_,(later.2 _ _ node).1,Object.own_put _ _ _⟩

abbrev ordinary := @TemporalInstance.ordinary S

abbrev Tested (r : Realm) (w : World S) (g : Scenario) (i : ObjectId) :=
  TemporalInstance.Tested r w g.family i

theorem tested (live : Live r e g w)
    (node : w.heap.node i = some {prototype := some (r.prototype g.family)}) : Tested r w g i :=
  TemporalInstance.tested live.1.site live.2 node

end JsProof.Test262.TemporalEraValidation

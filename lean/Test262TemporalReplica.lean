import Test262TemporalReplicaRun

/-!
The raw source determines both the harness dependency and the complete two-constant Script. The proof is quantified over every compatible realm and is instantiated by the registered-accessor witness.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalReplica
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalHelpers (Helper)
open Projection (Scalar)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t z : World S} {f : Family} {i j : ObjectId} {v : Payload}
variable {r : Realm} {a b : World S} {strict : Bool}
open TemporalBuiltin (Resolved resolved)
open TopLevel (Env)
open TopLevel.Constants (Initialized Declared)
variable {p : Program}

def Verified (strict : Bool) (p : Program) :=
  Checked p ∧ ∀ (S : Type) (r : Realm) (g : Object) (w : World S),
    Live r p.input.family w → ∃ z, Executed strict p r g w z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p :=
  ⟨checked ok,fun _ _ g _ h => runs strict g h (checked ok)⟩

theorem realized (h : Verified strict p) :
    ∃ z, Executed strict p (realm p.input.family) {} (world p.input.family) z :=
  h.2 Unit _ {} _ (ready _)

def Certified (helpers strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.expect.usesHelper = helpers ∧ Verified strict p

theorem prove {src header body : String} {ts : Tokens} {p : Program} {helpers : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (helper : p.expect.usesHelper = helpers)
    (ok : check p = true) (strict : Bool) : Certified helpers strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,helper,verified ok strict⟩

end JsProof.Test262.TemporalReplica

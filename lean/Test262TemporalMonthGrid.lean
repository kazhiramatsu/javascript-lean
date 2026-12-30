import Test262TemporalMonthGridRun

/-!
Certify all iterations of the parsed calendar property table in any live realm, with a concrete realm to witness the assumptions.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthGrid
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalAccessor (Site Realm Source Live Converted Obtained)
open TemporalWeekGrid (Home Extra Receiver)
open TemporalLex (Reader take word)
open GeneratorMeta (key V ascii)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalWeekGrid (Origin project projected)
open Projection (Scalar)
variable {S : Type} {w u t z : World S} {i j d k : ObjectId} {s : Site} {r : Realm}
  {e : Extra} {a : Row} {v y : Payload} {strict : Bool} {p : Program}

open TemporalWeekGrid (initial handles world possible)

def Verified (strict : Bool) (p : Program) :=
  p.site.field ∈ TemporalAPI.getters p.site.family.name ∧
    ∀ {S : Type} {r e} {w : World S} (d : ObjectId), Home r e p.site w →
      ∃ z, Runs strict r e d p w z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨TemporalGetter.member ok.1.1,fun d h => runs strict d h (of_decide_eq_true ok.1.2) ok.2⟩

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ z, Runs strict (initial p.site) handles (world p.site).heap.nodes.length p
      ((world p.site).push (Arrays.build none 0 []) none) z

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have v := verified ok strict
  have home := (possible p.site).keep (World.push_preserves _ (Arrays.build none 0 []) none)
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,v,
    v.2 (world p.site).heap.nodes.length home⟩

end JsProof.Test262.TemporalMonthGrid

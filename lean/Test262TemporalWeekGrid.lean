import Test262TemporalWeekGridRun

/-!
Source certificate for ISO getter scripts with direct observations, counted loops and BigInt day multiples. Both the universal statement and the concrete realm trace are required.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWeekGrid
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalAccessor (Site Source Realm Live Lookup Converted Obtained)
open Projection (Scalar)
open TemporalLex (Reader take word string endTest)
open GeneratorMeta (key V ascii)
variable {S : Type} {w u t z : World S} {i j : ObjectId} {s : Site} {r : Realm}
  {a : Row} {b : Block} {l : Loop} {p : Program} {x : Receiver} {v y : Payload}
  {strict : Bool} {k : Nat}
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TemporalStringPrecision (Bound bound)
variable {e : Extra} {src : Source}
open TemporalBuiltin (Resolved resolved)
open CountedLoop (value Increment exact_increment)
open TopLevel (Env)

def Globals (strict : Bool) (p : Program) :=
  ∀ scale, p.scale = some scale → TemporalDayEdge.Evaluates scale scale.value ∧
    TemporalDayEdge.Declared strict "nsPerDay" (.primitive (.big scale.value)) ∧
    TemporalDayEdge.Declared strict "zdt" .undef

def Verified (strict : Bool) (p : Program) :=
  p.site.field ∈ TemporalAPI.getters p.site.family.name ∧ Globals strict p ∧
    ∀ {S : Type} {r e} {w : World S}, Home r e p.site w →
      ∃ z, Runs strict r e p.site p.blocks w z ∧ w.extendsHeap z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  obtain ⟨listed,items⟩ := checked ok
  exact ⟨listed,(fun scale _ => ⟨TemporalDayEdge.evaluated scale,
    TemporalDayEdge.declared _ _ _,TemporalDayEdge.declared _ _ _⟩),fun h => runs strict h items⟩

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ z, Runs strict (initial p.site) handles p.site p.blocks (world p.site) z

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have v := verified ok strict
  obtain ⟨z,run,_⟩ := v.2.2 (possible _)
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,v,z,run⟩

end JsProof.Test262.TemporalWeekGrid

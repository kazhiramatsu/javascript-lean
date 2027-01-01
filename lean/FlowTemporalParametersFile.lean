import FlowTemporalParametersImage

/-!
Temporal constructor-parameter tests retain both the universal realm
claim and the original concrete non-vacuity witness. The latter now
executes the same VM program as the former. See executed_iff for exact
agreement at a fixed final world and at_row for its address map.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalParametersComposition
open Objects Objects.Temporal TemporalParameters
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalHelpers (Helper)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalNewRequired (Home)
open TemporalRelations (Pending)
open TopLevel (Goal Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S A B : Type} {sys : Machine S} {w u t : World S} {e b c : Env} {s : Seed}
  {g : Goal} {h : Helper} {r : Realm} {err : TypeErrorInfo} {strict : Bool}
  {v : Payload} {i j : ObjectId} {x : Row} {k : Key} {ks : List Key} {a : V} {vs : List V}
  {xs ys : List Row} {p : TemporalParameters.Program} {global : Object} {terms : Terms}


open TemporalInvalid.Example (realm)
open TemporalNewRequired (world)

def File (strict : Bool) (p : TemporalParameters.Program) :=
  ∀ {S : Type} {r : Realm} {err : TypeErrorInfo} {w : World S} (global : Object),
    Home r err p.family w → ∃ t c, Trace (program strict r p global) w c t

theorem file_iff : File strict p ↔ Verified strict p := by
  constructor
  · intro all S r err w global live
    obtain ⟨t,run⟩ := all global live
    exact ⟨t,executed_iff.mp run⟩
  · intro all S r err w global live
    obtain ⟨t,run⟩ := all global live
    exact ⟨t,executed_iff.mpr run⟩

theorem realized (ok : File strict p) :
    ∃ t c, Trace (program strict realm p {}) (world p.family) c t :=
  ok {} (TemporalNewRequired.possible _)

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File strict p ∧
    ∃ t c, Trace (program strict realm p {}) (world p.family) c t

theorem certified_iff {effective : String} :
    Certified strict effective ↔ TemporalParameters.Certified strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr file_iff (exists_congr fun _ => executed_iff)))

theorem prove {src header body : String} {ts : TemporalParameters.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have file : File strict p := file_iff.mpr (verified ok strict)
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,file,realized file⟩

end JsProof.Test262.TemporalParametersComposition

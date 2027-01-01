import FlowTemporalDurationStringPost

/-!
Duration strings, with and without the helper. The VM constructs the heap from
the live realm. The earlier relation supplies existence for checked sources.
Projection and determinism hold independently of the static acceptance check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationStringComposition
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (key V)
open TemporalInvalid (Realm Site)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open TemporalShiftSeriesComposition (make make_iff stored stored_iff verify verify_iff Frame
  combine stationary allocation_frame)
variable {S : Type} {sys : Machine S} {r : Realm} {s : Site} {w t u z h : World S}
  {f : Family} {i j a b : ObjectId} {x y : Payload} {d : Duration} {value : V}
  {strict helper sub first : Bool} {text : Text} {n : Int} {name : String}
open TemporalDurationString (Argument Call Query Statement Make Stored Ambient Expect Observed
  Converted Invocation Epoch Left Compared Env fresh reserve Answer Runs Locals)
variable {expected : Expect} {result : TemporalDurationString.Result} {e : Env}
  {p : TemporalDurationString.Program} {q : Query} {arg : Argument} {op : Call}
open TemporalShiftSeries (Locations put)
variable {loc : Locations} {flag : Bool} {items rest : List Statement}
variable {item : Statement}
variable {state dest : Bindings}

open TemporalDurationString (lexAll parse check)


def File (strict helper : Bool) (p : TemporalDurationString.Program) : Prop :=
  p.site.target.Listed ∧ ∀ {S : Type} (r : Realm) (w : World S), Ambient r p.site w →
    ∃ t, Executes strict helper r p.site initial p.steps w t ∧ Frame w t (count p.steps) ∧
      (World.Coherent r.prototype w → World.Coherent r.prototype t)

theorem file_iff : File strict helper p ↔ TemporalDurationString.Verified strict helper p := by
  constructor
  · rintro ⟨listed,run⟩
    refine ⟨listed,?_⟩
    intro S r w live
    obtain ⟨t,vm,size,_⟩ := run r w live
    exact ⟨t,execution_iff.mp vm,size.extendsHeap⟩
  · rintro ⟨listed,run⟩
    refine ⟨listed,?_⟩
    intro S r w live
    obtain ⟨t,proof,_⟩ := run r w live
    have vm := (execution_iff (state := initial)).mpr proof
    exact ⟨t,vm,frame vm,proof.coherent⟩

theorem canonical_result (ok : check helper p = true) (strict : Bool)
    (live : Ambient r p.site w) :
    ∃ t, TemporalPlans.evaluate (program strict helper r p.site initial p.steps) w = some ((),t) ∧
      Executes strict helper r p.site initial p.steps w t ∧
      ∀ u, Runs strict helper r p.site false [] w p.steps u ↔ u = t := by
  obtain ⟨t,vm,_⟩ := (file_iff.mpr (TemporalDurationString.verified ok strict)).2 r w live
  exact ⟨t,computed.mpr (execution_iff.mp vm),vm,fun _ =>
    ⟨fun h => (unique vm h).symm,fun eq => eq.symm ▸ execution_iff.mp vm⟩⟩

def Pass (helper strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧ File strict helper p

theorem pass_iff {src : String} :
    Pass helper strict src ↔ TemporalDurationString.Pass helper strict src :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right' (and_congr_right' file_iff)

def Certified (helper strict : Bool) (src : String) :=
  Pass helper strict src ∧
  ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧
    ∃ r, ∃ w t : World Unit, Ambient r p.site w ∧ World.Coherent r.prototype w ∧
      Executes strict helper r p.site initial p.steps w t ∧ World.Coherent r.prototype t

theorem certify {src : String} (proof : Pass helper strict src) : Certified helper strict src := by
  refine ⟨proof,?_⟩
  obtain ⟨ts,p,lex,parsed,_,run⟩ := proof
  have start := TemporalDurationString.Example.coherent p.site
  have ready := TemporalDurationString.Example.ambient p.site
  obtain ⟨t,vm,_,preserved⟩ := run _ _ ready
  exact ⟨_,_,lex,parsed,_,_,t,ready,start,vm,preserved start⟩

theorem certified_iff {src : String} :
    Certified helper strict src ↔ TemporalDurationString.Certified helper strict src :=
  ⟨fun proof => TemporalDurationString.certify (pass_iff.mp proof.1),
    fun proof => certify (pass_iff.mpr proof.1)⟩

theorem pass {src header body ts} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check helper p = true) (strict : Bool) : Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,file_iff.mpr (TemporalDurationString.verified ok strict)⟩

end JsProof.Test262.TemporalDurationStringComposition

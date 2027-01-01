import FlowTemporalDurationOperandPost

/-!
Object duration arguments. One parameterized VM trace for every admissible realm
and one execution on the actual sample graph. The canonical computation starts
with that realm alone. All final heaps accepted by the earlier proof coincide.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationOperandComposition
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
open TemporalDurationString (Make Stored Ambient Expect Observed Converted)
open TemporalDurationOperand
variable {act : Action} {p : TemporalDurationOperand.Program}

def File (strict helper : Bool) (p : TemporalDurationOperand.Program) : Prop :=
  p.call.site.target.Listed ∧ ∀ {S : Type} (r : Realm) (w : World S), Ambient r p.call.site w →
    ∃ t, Executes strict helper r p w t ∧ Frame w t (count p.call) ∧
      (World.Coherent r.prototype w → World.Coherent r.prototype t)

theorem file_iff : File strict helper p ↔ Verified strict helper p := by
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
    have vm := execution_iff.mpr proof
    exact ⟨t,vm,frame vm,proof.coherent⟩

theorem canonical_result (ok : check helper p = true) (strict : Bool)
    (live : Ambient r p.call.site w) :
    ∃ t, TemporalPlans.evaluate (program strict helper r p) w = some ((),t) ∧
      Executes strict helper r p w t ∧
      ∀ u, Runs strict helper r p w u ↔ u = t := by
  obtain ⟨t,vm,_⟩ := (file_iff.mpr (verified ok strict)).2 r w live
  exact ⟨t,computed.mpr (execution_iff.mp vm),vm,fun _ =>
    ⟨fun h => (unique vm h).symm,fun eq => eq.symm ▸ execution_iff.mp vm⟩⟩

def Pass (helper strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧ File strict helper p

theorem pass_iff {src : String} :
    Pass helper strict src ↔ TemporalDurationOperand.Pass helper strict src :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right' (and_congr_right' file_iff)

def Certified (helper strict : Bool) (src : String) :=
  Pass helper strict src ∧
  ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧
    ∃ r, ∃ w t : World Unit, Ambient r p.call.site w ∧ World.Coherent r.prototype w ∧
      Executes strict helper r p w t ∧ World.Coherent r.prototype t

theorem certify {src : String} (proof : Pass helper strict src) : Certified helper strict src := by
  refine ⟨proof,?_⟩
  obtain ⟨ts,p,lex,parsed,_,run⟩ := proof
  have start := TemporalDurationString.Example.coherent p.call.site
  have ready := TemporalDurationString.Example.ambient p.call.site
  obtain ⟨t,vm,_,preserved⟩ := run _ _ ready
  exact ⟨_,_,lex,parsed,_,_,t,ready,start,vm,preserved start⟩

theorem certified_iff {src : String} :
    Certified helper strict src ↔ TemporalDurationOperand.Certified helper strict src :=
  ⟨fun proof => TemporalDurationOperand.certify (pass_iff.mp proof.1),
    fun proof => certify (pass_iff.mpr proof.1)⟩

theorem pass {src header body ts} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check helper p = true) (strict : Bool) : Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,file_iff.mpr (verified ok strict)⟩

end JsProof.Test262.TemporalDurationOperandComposition

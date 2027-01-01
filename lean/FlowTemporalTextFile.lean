import FlowTemporalTextEach

/-!
Both profiles use one plan. Presence of the helper, the admitted
method and nonempty examples remain explicit. Successful execution
must work on every live realm and determines one final world.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTextComposition
open Objects Objects.Temporal TemporalText
open GeneratorMeta (V num)
open TemporalInvalid (Site Live Ready)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff slot)
open IntrinsicOwn (Reads)
open Flow (Runs)
variable {S : Type} {w t u z : World S} {r : TemporalInvalid.Realm} {strict helpers : Bool}
  {p : TemporalText.Program} {sys : Machine S} {i a : ObjectId} {f : Family}
  {e : TemporalText.Example} {v : ISO.Reading} {b : Option ISO.Reading} {out : Answers}

open TemporalInvalidComposition (read_step)

def compile (strict : Bool) (r : TemporalInvalid.Realm) (p : TemporalText.Program) :
    Code S Unit :=
  (prepare r p).bind fun pair =>
    seq (slot pair.2 Assign.lengthKey (num p.examples.length))
      (each strict r p pair.1 pair.2 0 p.examples)

def Executes (strict : Bool) (r : TemporalInvalid.Realm) (p : TemporalText.Program)
    (w t : World S) : Prop :=
  Trace (compile strict r p) w () t

theorem executes_iff : Executes strict r p w t ↔
    ∃ i a start, Initialize r w p i a start ∧
      Reads start.heap a Assign.lengthKey (num p.examples.length) ∧
      ForEach strict r p i a start 0 p.examples t := by
  rw [Executes,trace_iff,compile,Runs.bind_iff]
  constructor
  · rintro ⟨⟨_,_⟩,_,init,tail⟩
    obtain ⟨length,calls⟩ := read_step.mp tail
    exact ⟨_,_,_,prepare_iff.mp init,length,each_iff.mp calls⟩
  · rintro ⟨i,a,_,init,length,calls⟩
    exact ⟨(i,a),_,prepare_iff.mpr init,read_step.mpr ⟨length,each_iff.mpr calls⟩⟩

theorem preserves (run : Executes strict r p w t) : w.extendsHeap t := by
  obtain ⟨_,_,_,init,_,calls⟩ := executes_iff.mp run
  exact World.append (prepare_preserves init) (each_preserves calls)

theorem executed_iff : (∃ t, Executes strict r p w t) ↔ Executed strict p r w := by
  constructor
  · rintro ⟨_,run⟩
    obtain ⟨_,_,_,init,length,calls⟩ := executes_iff.mp run
    exact ⟨_,_,_,_,init,length,calls,preserves run⟩
  · rintro ⟨_,_,_,_,init,length,calls,_⟩
    exact ⟨_,executes_iff.mpr ⟨_,_,_,init,length,calls⟩⟩

theorem unique (one : Executes strict r p w t) (two : Executes strict r p w u) : t = u :=
  (TemporalWorld.unique one two).2


def File (helpers strict : Bool) (p : TemporalText.Program) : Prop :=
  p.first.usesHelper = helpers ∧ p.action.site.target.Listed ∧ p.action.site.goal.isSome = true ∧
    Allowed p ∧ p.examples.isEmpty = false ∧
    ∀ (S : Type) (r : TemporalInvalid.Realm) (w : World S), Live r p.action.site w →
      ∃ t, Executes strict r p w t

theorem file_iff : File helpers strict p ↔ Verified helpers strict p := by
  constructor
  · rintro ⟨helper,listed,goal,allowed,ne,run⟩
    exact ⟨helper,listed,goal,allowed,ne,fun S r w live => executed_iff.mp (run S r w live)⟩
  · rintro ⟨helper,listed,goal,allowed,ne,run⟩
    exact ⟨helper,listed,goal,allowed,ne,fun S r w live => executed_iff.mpr (run S r w live)⟩

theorem check_sound (ok : check helpers p = true) (strict : Bool) : File helpers strict p :=
  file_iff.mpr (verified ok strict)

theorem realized (ok : File helpers strict p) :
    ∃ t, Executes strict TemporalInvalid.Example.realm p
      (TemporalInvalid.Example.world p.action.site) t :=
  ok.2.2.2.2.2 _ _ _ (TemporalInvalid.Example.live _)

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File helpers strict p

theorem pass_iff {effective : String} :
    Pass helpers strict effective ↔ TemporalText.Pass helpers strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check helpers p = true) (strict : Bool) : Pass helpers strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,check_sound ok strict⟩

end JsProof.Test262.TemporalTextComposition

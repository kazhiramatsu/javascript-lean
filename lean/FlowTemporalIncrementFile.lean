import FlowTemporalIncrementScript

/-!
Temporal rounding-increment scripts. Source, lexical mode and parser are
unchanged. The VM allocates operands and any shared spread input, runs
the per-expression loop, then exposes the heap left after the final
caught RangeError. Executed and the VM agree on that exact heap for any
admitted starting world. The only erased data are unused setup names.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIncrementComposition
open Objects Objects.Temporal TemporalIncrement
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalOptions (Clean fieldKey)
open Values (Number Text)
open GeneratorMeta (V key)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff deterministic)
open Flow (Runs)
variable {S A : Type} {sys : Machine S} {w t u h : World S} {r : Realm}
  {i j d : ObjectId} {p : TemporalIncrement.Program} {l : Layout} {f : Options.Field}
  {v : Objects.Value} {x : Number} {s : Text} {e : TemporalIncrement.Expr}
  {strict : Bool} {global : Object} {ids : Ids} {xs ys : List TemporalIncrement.Expr}


def File (strict : Bool) (p : TemporalIncrement.Program) :=
  Checked p ∧ ∀ (S : Type) (r : Realm) (w : World S),
    Live r p.site w → Clean r w → ∀ global,
      ∃ t, Trace (program strict global r p) w () t ∧ w.extendsHeap t

theorem file_iff : File strict p ↔ Verified strict p := by
  constructor
  · rintro ⟨ok,all⟩
    refine ⟨ok,fun S r w live clean => ?_⟩
    obtain ⟨t,run,_⟩ := all S r w live clean {}
    exact ⟨t,(executed_iff live clean ok).mp run⟩
  · rintro ⟨ok,all⟩
    refine ⟨ok,fun S r w live clean global => ?_⟩
    obtain ⟨t,exec⟩ := all S r w live clean
    refine ⟨t,(executed_iff live clean ok).mpr exec,?_⟩
    obtain ⟨_,_,_,_,_,ext⟩ := exec
    exact ext

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File strict p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TemporalIncrement.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl file_iff)

theorem pass {src header body : String} {ts : TemporalIncrement.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,file_iff.mpr (verified ok strict)⟩

theorem Pass.behavior {src : String} (h : Pass strict src) (global : Object) :
    ∃ ts p, LexedWith lexAll strict src ts ∧ parse ts = some p ∧
      (∃ r, ∃ w t : World Unit, Live r p.site w ∧ Clean r w ∧
        Trace (program strict global r p) w () t ∧ Executed strict r p w t) ∧
      ∀ e ∈ p.arguments, ∃ x, ValueOf e x ∧ Increment.Evaluates (some x) none ∧
        ∀ n, ¬ Increment.Evaluates (some x) (some n) := by
  obtain ⟨ts,p,lexed,parsed,file⟩ := h
  obtain ⟨r,w,t,live,clean,done⟩ := realized (file_iff.mp file)
  exact ⟨_,_,lexed,parsed,⟨r,w,t,live,clean,(executed_iff live clean file.1).mpr done,done⟩,
    fun _ mem => file.1.explains mem⟩

end JsProof.Test262.TemporalIncrementComposition

import FlowTemporalOptionsBody

/-!
Equivalence retains the initial-world assumptions, the distinction
between explicit bags and shorthand, and the universal realm quantifier.
The concrete realm witnesses nonvacuous execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOptionsComposition
open Objects Objects.Temporal TemporalOptions
open TemporalInvalid (Site Live Ready)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff)
open TemporalInvalidComposition (test_step)
open Values (Text)
open Flow (Runs)
variable {S : Type} {w t u v : World S} {r : TemporalInvalid.Realm} {strict : Bool}
  {p : TemporalOptions.Program} {sys : Machine S} {i j a : ObjectId} {x : Text}
  {k : Options.Kind} {lookup : Options.Lookup} {s err : Options.Step}
  {order : List Options.Step} {keys : List Options.Field}

def File (strict : Bool) (p : TemporalOptions.Program) : Prop :=
  Checked p ∧ ∀ (S : Type) (r : TemporalInvalid.Realm) (w : World S),
    Live r p.site w → Clean r w → ∃ t, Executes strict r p w t

theorem file_iff : File strict p ↔ Verified strict p :=
  and_congr_right fun ok => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun live => forall_congr' fun clean => exists_congr fun _ =>
      execution_iff ok live clean

theorem check_sound (ok : check p = true) (strict : Bool) : File strict p :=
  file_iff.mpr (verified ok strict)

theorem realized (ok : File strict p) :
    ∃ r, ∃ w t : World Unit, Live r p.site w ∧ Clean r w ∧ Executes strict r p w t := by
  obtain ⟨_,_,_,live,clean,done⟩ := TemporalOptions.realized (file_iff.mp ok)
  exact ⟨_,_,_,live,clean,(execution_iff ok.1 live clean).mpr done⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File strict p

theorem pass_iff {effective : String} : Pass strict effective ↔ TemporalOptions.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,check_sound ok strict⟩

end JsProof.Test262.TemporalOptionsComposition

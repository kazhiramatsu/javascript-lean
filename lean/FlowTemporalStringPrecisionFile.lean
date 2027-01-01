import FlowTemporalStringPrecisionCanonical

/-!
All pristine input realms and one inhabited Unit realm are retained.
The checker supplies safe literals. Relational inversion is for the
wider Exact literal domain of Input.Valid, using the exact constructor
instead of falsely claiming the conservative literal gate necessary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringPrecisionComposition
open Objects Objects.Temporal TemporalStringPrecision
open GeneratorMeta (V key)
open Objects.Temporal.Options (Step)
open Objects.Temporal.StringPrecision (Setting printValue Printed)
open TemporalInvalid (Live Realm)
open TemporalPrecision (Bag Pristine)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
variable {S : Type} {r : Realm} {w u t z : World S} {sys : Machine S}
  {strict : Bool} {i j fn : ObjectId} {v : Payload} {f : Family}
  {b : Bag} {cfg : Setting} {q : Query} {p : TemporalStringPrecision.Program}
  {xs ys : List Query}

def File (strict : Bool) (p : TemporalStringPrecision.Program) :=
  ∀ {S : Type} {r fn} {w : World S}, Live r (site p.input.family) w → Pristine r fn w →
    ∃ v i u t, TemporalWorld.Trace (compile strict r fn p) w (v,i,u) t

theorem file_iff : File strict p ↔ Verified strict p := by
  constructor
  · intro h S r fn w live clean
    obtain ⟨_,_,_,_,run⟩ := h live clean
    exact ⟨_,_,_,_,execution_iff.mp run⟩
  · intro h S r fn w live clean
    obtain ⟨_,_,_,_,run⟩ := h live clean
    exact ⟨_,_,_,_,execution_iff.mpr run⟩

theorem constructed (strict : Bool) (ok : check p = true) : File strict p := by
  intro S r fn w live clean
  unfold check at ok
  cases hit : p.input.evaluate with
  | none => rw [hit] at ok; cases ok
  | some v =>
    rw [hit] at ok
    exact ⟨_,_,_,_,canonical strict live clean (TemporalConstruct.valid hit) ok⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File strict p ∧
    ∃ r fn, ∃ w : World Unit, Live r (site p.input.family) w ∧ Pristine r fn w ∧
      ∃ v i u t, TemporalWorld.Trace (compile strict r fn p) w (v,i,u) t

theorem pass_iff {effective : String} :
    Pass strict effective ↔ Certified strict effective := by
  refine exists_congr fun _ => exists_congr fun _ =>
    and_congr_right' (and_congr_right' (and_congr file_iff ?_))
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right' (and_congr_right' (exists_congr fun _ => exists_congr fun _ =>
      exists_congr fun _ => exists_congr fun _ => execution_iff))

theorem pass {src header body : String} {ts : Tokens} {p : TemporalStringPrecision.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) := by
  have valid : File strict p := constructed strict ok
  obtain ⟨r,fn,w,live,clean⟩ := TemporalPrecision.witness (site p.input.family)
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,valid,r,fn,w,live,clean,
    valid live clean⟩

end JsProof.Test262.TemporalStringPrecisionComposition

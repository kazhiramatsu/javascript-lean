import FlowTemporalDurationRejectCanonical

/-!
The syntax checker fixes the call and permitted rejection cases. In
every compatible realm a plan executes through all caught exceptions.
The original judgment hides the final world, which is recoverable by
canonical_result. The same plan applies to both Script modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationRejectComposition
open Objects Objects.Temporal TemporalDurationReject
open Values (Text Number)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean Global Fault TypeErrorInfo)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u z m : World S} {r : Realm} {e : TypeErrorInfo}
  {i j fn : ObjectId} {strict : Bool} {f : Fault} {c : TemporalDurationReject.Call}
  {xs ys : Fields} {ks : List Part} {k : Part} {x : V} {v : Option Scalar} {d : Duration}
  {a : Shape} {arg : Argument} {opt : Option Text} {p : TemporalDurationReject.Program}

def File (strict : Bool) (p : TemporalDurationReject.Program) :=
  Admitted p.call ∧ good p.call p.body = true ∧
    ∀ (S : Type) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId) (w : World S),
      Global r e p.call.site w → Pristine r fn w →
        ∃ t, TemporalWorld.Trace (compile strict r e fn p) w () t

theorem file_iff : File strict p ↔ Verified strict p := by
  constructor
  · rintro ⟨ok,tests,run⟩
    exact ⟨ok,tests,fun S r e fn w live clean =>
      (execution_iff ok live clean).mp (run S r e fn w live clean)⟩
  · rintro ⟨ok,tests,run⟩
    exact ⟨ok,tests,fun S r e fn w live clean =>
      (execution_iff ok live clean).mpr (run S r e fn w live clean)⟩

theorem constructed (strict : Bool) (h : check p = true) : File strict p := by
  rw [check,Bool.and_eq_true] at h
  have ok := admitted h.1
  refine ⟨ok,h.2,?_⟩
  intro S r e fn w live clean
  obtain ⟨_,done,_⟩ := total (p := p) strict ok h.2 live clean
  exact ⟨_,canonical_trace.mp done⟩

theorem realized (h : File strict p) :
    ∃ r e fn, ∃ w t : World Unit, Global r e p.call.site w ∧ Pristine r fn w ∧
      TemporalWorld.Trace (compile strict r e fn p) w () t ∧
      canonical strict r e fn p w = some ((),t) ∧ Ended strict r e fn p w t := by
  obtain ⟨_,_,_,_,global,clean⟩ := possible p.call.site
  obtain ⟨_,trace⟩ := h.2.2 Unit _ _ _ _ global clean
  exact ⟨_,_,_,_,_,global,clean,trace,canonical_trace.mpr trace,
    (trace_ended h.1 global clean).mp trace⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File strict p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TemporalDurationReject.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => file_iff

theorem pass {src header body : String} {ts : Tokens} {p : TemporalDurationReject.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,constructed strict ok⟩

end JsProof.Test262.TemporalDurationRejectComposition

import Test262TemporalEarlyFieldsRun

/-!
Certify the effective Script for every compatible factory realm in both modes. Exhibit the installed realm to discharge the execution hypotheses.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalEarlyFields
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Live Caught)
open TemporalTypes (Part Bag Stored Clean Access Seen)
variable {S T : Type} {w t u z : World S} {i j : ObjectId} {f : Family}
variable {r : Realm} {strict : Bool} {xs : Bag} {ks : List Part}

variable {p : Program}

def Executed (strict : Bool) (r : Realm) (p : Program) (w z : World S) :=
  ∃ errors, Trace strict r p.family w p.samples errors z ∧
    errors.Nodup ∧ errors.length = p.samples.length ∧
    ∀ j ∈ errors, w.heap.node j = none ∧ z.heap.node j = some (TemporalInvalid.rangeObject r)

def Verified (strict : Bool) (p : Program) :=
  (site p.family).target.Listed ∧ p.samples.isEmpty = false ∧
  ∀ (S : Type) (r : Realm) (w : World S),
    Live r (site p.family) w → Clean r w → ∃ z, Executed strict r p w z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true'] at ok
  refine ⟨TemporalBuiltin.listed ok.1.1.2,ok.1.2,?_⟩
  intro S r w live clean
  obtain ⟨_,_,h⟩ := run strict live clean ok.2
  obtain ⟨_,len,unique,all⟩ := h.summary
  exact ⟨_,_,h,unique,len,all⟩

open TemporalInvalid.Example in
theorem realized (h : Verified strict p) :
    ∃ z, Executed strict realm p (world (site p.family)) z :=
  h.2.2 _ _ _ (live _) ⟨{},rfl,rfl,fun _ => rfl⟩

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem prove {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalEarlyFields

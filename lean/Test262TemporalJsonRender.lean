import Test262TemporalJsonRenderProgram

/-!
The array loop and the sequential reassignments are proved for both
Script modes and for all heaps providing the required intrinsics.
A concrete realm witnesses these hypotheses.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalJsonRender
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word string endTest)

variable {S : Type} {r : Realm} {w t u : World S} {f : Family} {m : Method}
  {i a : ObjectId} {x : Row} {xs : List Row} {p : Program}

def Executed (strict : Bool) (r : Realm) (p : Program) (w t : World S) : Prop :=
  if p.table then p.method = .json ∧ Loop r p.family w p.rows t
  else Reassign strict r p.method p.family w p.rows t

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {r} {w : World S}, Live r p.method p.family w →
    ∃ t, Executed strict r p w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S r w live
  obtain ⟨shape,rows⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨bound,mode⟩ := of_decide_eq_true shape
  unfold Executed
  cases kind : p.table with
  | false => exact reassign strict live rows
  | true =>
    have json := mode kind
    rw [json] at live
    obtain ⟨t,steps⟩ := loop live rows bound
    exact ⟨t,json,steps⟩

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ t, Executed strict TemporalInvalid.Example.realm p (Example.world p.method p.family) t

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have valid : Verified strict p := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,valid,valid (Example.live _ _)⟩

end JsProof.Test262.TemporalJsonRender

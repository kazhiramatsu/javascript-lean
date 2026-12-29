import Test262TypedCtorBackedRead
import Test262TypedCtorBackedBuffer
import Test262TypedSpan

/-!
The factory parameter is ignored by both callbacks. Quantify over every
factory roster, including a possible immutable helper, while constructing
only the original unmodified SharedArrayBuffer and ordinary copy.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorBacked
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Factory Features Visits)
open TypedArrayStates (targetId bufferId)
open TypedArrays.Construction (Geometry Initialized)
open TypedArrays.Species (big)
open TypedArrays.Copy (geometry target)
open TypedCtorCopy (destination)

def verify (p : Program) :=
  decide (p.expected = .ordinary) && (kinds p.wide).all fun e =>
    usable p.bytes e && decide (big e = p.wide)

structure Copy (shared : Bool) (n : Nat) (e d : Element) (le : Bool) : Prop where
  source : View shared n e
  targetPrototype : TypedArrayInstances.PrototypeRead d (TypedArrayFamily.address .prototype d)
  copy : TypedCtorCopy.Result (sample e n) d (n/e.bytes) le
  buffer : Buffer.Observed shared (sample e n) d

theorem copied {shared n e d} (ready : View shared n e) (same : big e = big d) (le : Bool) :
    Copy shared n e d le := by
  have placed := ready.copied same le
  exact ⟨ready,TypedArrayInstances.prototype_read _,placed,Buffer.observed placed.initialized _⟩

def roster (flags : Features) (wide : Bool) (P : Element → Prop) :=
  TypedSpan.Every (fun _ => Visits P (kinds wide)) flags.factories

theorem visits {flags : Features} {wide : Bool} {P : Element → Prop}
    (ok : ∀ e ∈ kinds wide, P e) : roster flags wide P :=
  TypedSpan.every (fun _ _ => TypedArrayFamily.visits_iff.mpr ok)

def Passed (p : Program) :=
  p.expected = .ordinary ∧ ∀ flags le, roster flags p.wide fun e =>
    View true p.bytes e ∧ roster flags p.wide fun d =>
      Copy true p.bytes e d le

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨tag,every⟩ := Bool.and_eq_true_iff.mp ok
  have each := (checked_all _ _).mp every
  refine ⟨of_decide_eq_true tag,fun _ le => visits fun e hit => ?_⟩
  obtain ⟨ready,src⟩ := Bool.and_eq_true_iff.mp (each e hit)
  have sourceReady := view ready true
  refine ⟨sourceReady,visits fun d target => ?_⟩
  have dst := (Bool.and_eq_true_iff.mp (each d target)).2
  exact copied sourceReady ((of_decide_eq_true src).trans (of_decide_eq_true dst).symm) le

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedCtorBacked

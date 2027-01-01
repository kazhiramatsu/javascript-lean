import Test262TemporalOptions
import FlowTemporalInvalidBinding

/-!
Materialize the first and optional second operands in declaration
order. Recover the external context invariant from those same
allocations by determinism.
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
open Values (Text)
open Flow (Runs)
variable {S : Type} {w t u v : World S} {r : TemporalInvalid.Realm} {strict : Bool}
  {p : TemporalOptions.Program} {sys : Machine S} {i j a : ObjectId} {x : Text}
  {k : Options.Kind} {lookup : Options.Lookup} {s err : Options.Step}
  {order : List Options.Step} {keys : List Options.Field}

open TemporalInvalidComposition (construct construct_iff construction_preserves)

def prepare (r : TemporalInvalid.Realm) (p : TemporalOptions.Program) :
    Code S (ObjectId × ObjectId) :=
  (construct r p.first.input).bind fun i =>
    match p.second with
    | none => .done (i,i)
    | some item => (construct r item.input).bind fun j => .done (i,j)

theorem setup_iff : Runs sys (prepare r p) w (i,j) u ↔ Setup r w p i j u := by
  rw [prepare,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,later⟩
    cases h : p.second with
    | none => rw [h] at later; cases later; exact .one (construct_iff.mp first) h
    | some item =>
      rw [h] at later
      obtain ⟨_,_,second,done⟩ := Runs.bind_iff.mp later
      cases done
      exact .two (construct_iff.mp first) h (construct_iff.mp second)
  · intro done
    cases done with
    | one first eq => exact ⟨_,_,construct_iff.mpr first,by rw [eq]; exact .done⟩
    | two first eq second =>
      refine ⟨_,_,construct_iff.mpr first,?_⟩
      rw [eq]
      exact Runs.bind (construct_iff.mpr second) .done

theorem setup_preserves (made : Setup r w p i j u) : w.extendsHeap u := by
  cases made with
  | one first _ => exact construction_preserves first
  | two first _ second => exact World.append (construction_preserves first) (construction_preserves second)

theorem context (checked : Checked p) (live : Live r p.site w) (clean : Clean r w)
    (made : Setup r w p i j u) : Context r u p i j := by
  obtain ⟨_,_,_,constructed,pair,later⟩ := TemporalOptions.setup r w checked
  obtain ⟨eq,rfl⟩ := TemporalWorld.deterministic (sys := TemporalWorld.system)
    (setup_iff.mpr made) (setup_iff.mpr constructed)
  cases eq
  exact ⟨live.preserved later,clean.preserved later,pair⟩

end JsProof.Test262.TemporalOptionsComposition

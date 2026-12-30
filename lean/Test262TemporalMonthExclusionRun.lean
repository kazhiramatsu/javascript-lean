import Test262TemporalMonthExclusionLoop

/-!
Instantiate the Script variable before the first assertion.
Preserve the method lookup and all earlier heap nodes from the first
literal request through the last dynamically formatted code.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthExclusion
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthBound
open TemporalMonthBound (Mode excluded LiteralObject OptionsObject)
open TemporalInvalid (Realm Site Live)
open TemporalLunarDelta (numeric)
open GeneratorMeta (ascii key)
open Objects.Intl
open TopLevel (Env)
open TemporalChain (Vars Write Declare)

variable {S : Type} {w t : World S} {r : Realm} {p : Program} {f : Family}
variable {x : Request} {inside : Bool} {i : Nat}

def Executed (strict : Bool) (r : Realm) (p : Program) (w t : World S) :=
  ∃ e a u z, Declare strict scope [index] e ∧ Initial strict r p.family w p.first u ∧
    Write strict e index (number 1) a ∧ Iterations strict r p u a 1 t z ∧
    Cell strict z 13 ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  p.first.isEmpty = false ∧ ∀ (S : Type) (r : Realm) (w : World S),
    Live r (site p.family) w → ∃ t, Executed strict r p w t

theorem verified (ok : check p) (strict : Bool) : Verified strict p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  refine ⟨ok.1.1,?_⟩
  intro S r w live
  obtain ⟨e,a,decl,init,cell⟩ := start strict
  obtain ⟨u,head,h⟩ := initial strict live ok.1.2
  obtain ⟨t,z,tail,ex,last⟩ := iterate strict (live.preserved h) cell (by decide) rfl ok.2
  exact ⟨t,e,a,u,z,decl,head,init,tail,last,World.append h ex⟩

theorem realized {strict : Bool} (ok : Verified strict p) :
    ∃ r, ∃ w t : World Unit, Live r (site p.family) w ∧ Executed strict r p w t := by
  have live := TemporalInvalid.Example.live (site p.family)
  obtain ⟨t,h⟩ := ok.2 _ _ _ live
  exact ⟨_,_,t,live,h⟩

end JsProof.Test262.TemporalMonthExclusion

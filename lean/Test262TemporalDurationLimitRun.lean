import Test262TemporalDurationLimitLoop

/-!
The proof quantifies over every admissible realm, including arbitrary
extra heap data. A separate construction exhibits such a realm for
every admitted site.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationLimit
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Fixture Live Ready Shared)
open TemporalDurationReject (Fields Argument Pristine Prepared Rejected)
open TemporalTypes (Available Literal Walk)

structure Program where
  use : Use
  rows : List Row
  deriving Lean.ToExpr

def check (p : Program) : Bool :=
  p.use.site.target.admitted && p.use.supports &&
  TemporalInvalid.prepared p.use.site p.use.binding &&
  decide (0 < p.rows.length ∧ p.rows.length ≤ Arrays.maxLength) &&
  p.rows.all invalid

def Initial (r : Realm) (fn : ObjectId) (p : Program) (w : World S) :=
  Live r p.use.site w ∧ Pristine r fn w

def Executed (strict : Bool) (r : Realm) (fn : ObjectId) (p : Program) (w t : World S) :=
  ∃ i u vs z a b, TemporalInvalid.Setup r w p.use.binding i u ∧
    Active r fn i p.use u ∧ Pairs r fn u p.rows vs z ∧ Literal r z vs a b ∧
    Loop strict r p.use i a vs.length b 0 p.rows vs t

def Verified (strict : Bool) (p : Program) :=
  0 < p.rows.length ∧ ∀ {S} (r : Realm) (fn : ObjectId) (w : World S), Initial r fn p w →
    ∃ t, Executed strict r fn p w t ∧ w.extendsHeap t

variable {p : Program} {strict : Bool}

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨listed,permitted⟩,ready⟩,nonempty,small⟩,all⟩ := ok
  refine ⟨nonempty,?_⟩
  intro S r fn w start
  obtain ⟨i,u,setup,same,ext⟩ := TemporalInvalid.setup r w ready
  have active : Active r fn i p.use u :=
    ⟨TemporalBuiltin.listed listed,permitted,start.1.preserved ext,
      start.2.preserved ext,same,ready⟩
  obtain ⟨vs,z,made,size,uz,loaded⟩ := pairs r fn u p.rows
  have bound : vs.length ≤ Arrays.maxLength := size.symm ▸ small
  obtain ⟨a,b,lit,items,zb⟩ := TemporalTypes.literal r z bound
  obtain ⟨t,run,bt⟩ := loop strict ((active.later uz).later zb) items (loaded _ zb) all
  exact ⟨t,⟨i,u,vs,z,a,b,setup,active,made,lit,run⟩,
    World.append (World.append ext uz) (World.append zb bt)⟩

theorem realized (h : Verified strict p) :
    ∃ r fn, ∃ w t : World Unit, Initial r fn p w ∧ Executed strict r fn p w t := by
  obtain ⟨r,e,fn,w,g,clean⟩ := TemporalDurationReject.possible p.use.site
  have init : Initial r fn p w := ⟨g.site,clean⟩
  obtain ⟨t,run,_⟩ := h.2 r fn w init
  exact ⟨_,_,_,_,init,run⟩

end JsProof.Test262.TemporalDurationLimit

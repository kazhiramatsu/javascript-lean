import Test262IntlDurationRejectLoop

/-!
The two probes follow the explicit throws in source order. Distinguish intrinsic construction, inherited method lookup, receiver validation and the actual duration errors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationReject
open Values Objects


open Intl.Duration (Store evaluate)
open IntlUnboundMethods (API installed ops)
open IntlBrand (r)

def verify (p : Program) := !p.rows.isEmpty && p.rows.all Trial.check

def initial (p : Program) := if p.list then build (api p.parts) else (api p.parts).created

structure Passed (p : Program) : Prop where
  abbreviation : (api p.parts).name = Read.mode p.parts
  registered : (api p.parts).site.Listed
  created : Intl.Created ops (fun _ => r.holder) .duration .omitted r.ctor
    (api p.parts).frame 11 (api p.parts).created
  active : p.rows.isEmpty = false
  singles : ∃ u, Series (api p.parts) (initial p) p.rows u ∧ Stable (api p.parts) u ∧
    (p.list = true → ∃ v w, Loop .fraction (api p.parts) u v ∧ Loop .infinity (api p.parts) v w)
  literal : p.list = true → JSONDecimal.Converts ⟨false,25,-1⟩ Probe.fraction.value
  lastKey : p.list = true → ∀ (probe : Probe) k, evaluate (probe.fields k) = some (report k)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.not_eq_true'] at ok
  have origin : Stable (api p.parts) (initial p) := by
    rw [initial]
    cases p.list with
    | true => exact (built _).2
    | false => exact stable _
  obtain ⟨t,reached,last⟩ := series ok.2 origin
  refine ⟨?_,IntlBrand.listed ?_,?_,ok.1,⟨t,reached,last,?_⟩,fun _ => exactFraction.1,fun _ => precise⟩
  · cases p.parts <;> rfl
  · cases p.parts <;> rfl
  · have same : (api p.parts).service = .duration := by cases p.parts <;> rfl
    rw [← same]
    exact installed _
  · intro table
    have layout : Layout (initial p) := by rw [initial,table]; exact (built _).1
    obtain ⟨u,first⟩ := loop .fraction last (reached.layout layout)
    obtain ⟨v,second⟩ := loop .infinity first.intact.1 first.intact.2
    exact ⟨u,v,first,second⟩
end JsProof.Test262.IntlDurationReject

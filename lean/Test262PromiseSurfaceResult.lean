import Test262PromiseSurfaceSteps

/-!
Exact own-property postcondition for any successful sequence. Only the targeted slots disappear. Every target must have existed initially, and the rest of a successful trace cannot probe any of them again.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseSurface
open Objects (ObjectId Object Key Descriptor)
open GeneratorMeta (Store)

def slot (h : Store) (i : ObjectId) (k : Key) : Option Descriptor :=
  (h.node i).bind (fun o => o.own k)

def Probe.address (s : Start) : Probe → Option (ObjectId × Key)
  | .data base k _ => (base.id s).map (fun i => (i,k))
  | .accessor _ => some (ctor,speciesKey)

def Probe.atKey (s : Start) (i : ObjectId) (k : Key) (p : Probe) :=
  decide (p.address s = some (i,k))

theorem removal_effect {h t : Store} {i : ObjectId} {k : Key}
    (step : Removed h t i k) (node : ∃ o, h.node i = some o) (j : ObjectId) (q : Key) :
    slot t j q = if (i,k) = (j,q) then none else slot h j q := by
  obtain ⟨o,hit⟩ := node
  by_cases same : j = i
  · subst j
    by_cases e : q = k
    · subst q
      obtain ⟨b,last,gone⟩ := step.gone
      rw [ite_eq_left rfl,slot,last]
      exact gone
    · have ne : (i,k) ≠ (i,q) := fun eq => e (congrArg Prod.snd eq).symm
      obtain ⟨_,last,kept,_,_⟩ := step.restricted.kept _ hit
      rw [ite_eq_right ne,slot,slot,last,hit]
      exact kept q e
  · have ne : (i,k) ≠ (j,q) := fun eq => same (congrArg Prod.fst eq).symm
    rw [ite_eq_right ne,slot,slot,step.restricted.other _ same]

theorem Effect.single {s h t p} (step : Effect s h t p) :
    ∃ i k d, p.address s = some (i,k) ∧ slot h i k = some d ∧
    Removed h t i k ∧ ∃ o, h.node i = some o := by
  cases step with
  | data id verified =>
    obtain ⟨o,v,w,e,_,_,node,hit,_⟩ := verified.observations
    refine ⟨_,_,.data v w e true,?_,?_,verified.removed,o,node⟩
    · rw [Probe.address,id]
      rfl
    · rw [slot,node]
      exact hit
  | accessor yes =>
    obtain ⟨o,node,own⟩ := yes.own
    refine ⟨ctor,speciesKey,speciesDescriptor,rfl,?_,yes.removed,o,node⟩
    rw [slot,node]
    exact own

theorem Effect.changed {s h t p} (step : Effect s h t p) (j : ObjectId) (q : Key) :
    slot t j q = if p.atKey s j q then none else slot h j q := by
  obtain ⟨i,k,_,whereAt,_,deleted,hit⟩ := step.single
  rw [removal_effect deleted hit,Probe.atKey,whereAt]
  by_cases eq : (i,k) = (j,q)
  · rw [ite_eq_left eq,ite_eq_left (decide_eq_true (congrArg some eq))]
  · have no : ¬decide (some (i,k) = some (j,q)) = true :=
      fun yes => eq (Option.some.inj (of_decide_eq_true yes))
    rw [ite_eq_right eq,ite_eq_right no]

theorem Steps.lookup {s h t qs} (steps : Steps s h qs t) (i : ObjectId) (k : Key) :
    slot t i k = if qs.any (Probe.atKey s i k) then none else slot h i k := by
  induction steps with
  | done => rfl
  | @more h t p qs u _ tested _ ih =>
    rw [ih,tested.changed,List.any_cons]
    cases p.atKey s i k <;> cases qs.any (Probe.atKey s i k) <;> rfl

theorem Steps.present {s h t qs} (steps : Steps s h qs t) (i : ObjectId) (k : Key)
    (hit : qs.any (Probe.atKey s i k) = true) : ∃ d, slot h i k = some d := by
  induction steps with
  | done => cases hit
  | @more h t p qs u _ tested _ ih =>
    rw [List.any_cons] at hit
    cases test : p.atKey s i k <;> rw [test] at hit
    · obtain ⟨d,later⟩ := ih hit
      rw [tested.changed,test] at later
      exact ⟨_,later⟩
    · obtain ⟨j,q,d,addr,existsAt,_⟩ := tested.single
      unfold Probe.atKey at test
      have same := Option.some.inj (addr.symm.trans (of_decide_eq_true test))
      cases same
      exact ⟨_,existsAt⟩

theorem no_repeat {s h t u qs p} (step : Effect s h t p) (rest : Steps s t qs u)
    (i : ObjectId) (k : Key) (same : p.atKey s i k = true) :
    qs.any (Probe.atKey s i k) = false := by
  cases found : qs.any (Probe.atKey s i k) with
  | false => rfl
  | true =>
    obtain ⟨_,slot⟩ := rest.present _ _ found
    rw [step.changed,same] at slot
    cases slot

end JsProof.Test262.PromiseSurface

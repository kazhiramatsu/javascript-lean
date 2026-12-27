import Test262RegexpFlagPropertyRead

/-! Standalone descriptor assertions, deletion and enumeration.
These scripts use no property helper. The loop can only increment its
counter on an exact string match, so the proof quantifies over all
for-in orders allowed by the ordinary object rules. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 11500

namespace JsProof.Test262.RegexpFlagDescriptor
open Objects
open StringFlags (prototype origin)
open RegexpFlagProperty (Site Before Probe nodes)

def visits (k : Key) : List Key → Nat
  | [] => 0
  | x :: xs => if x = k then visits k xs + 1 else visits k xs

theorem hidden {h : Heap S} {k : Key} (hit : h.node i = some o)
    (own : o.own k = some d) (nonenum : d.enumerable = false) :
    ¬ Properties.Enumerates h i k := by
  intro path
  cases path with
  | own node prop yes =>
    cases Option.some.inj (hit.symm.trans node)
    cases Option.some.inj (own.symm.trans prop)
    rw [nonenum] at yes
    cases yes
  | parent node empty =>
    cases Option.some.inj (hit.symm.trans node)
    rw [own] at empty
    cases empty

theorem count_zero {h : Heap S} {k : Key} (hit : h.node i = some o)
    (own : o.own k = some d) (nonenum : d.enumerable = false) (xs : List Key)
    (ok : ∀ x, x ∈ xs → Properties.Enumerates h i x) : visits k xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ne : x ≠ k := by
      intro eq
      cases eq
      exact hidden hit own nonenum (ok _ (.head _))
    rw [visits,ite_eq_right ne]
    exact ih (fun z member => ok z (.tail _ member))

inductive Program where
  | descriptor (site : Site) (probes : List Probe)
  | remove (site : Site) (present deleted remains : Bool)
  | loop (site : Site) (present enumerable : Bool) (count : Nat)
  deriving Repr, Lean.ToExpr

def check : Program → Bool
  | .descriptor s tests => !tests.isEmpty && tests.all (Probe.check s)
  | .remove _ first done last => decide (first = true ∧ done = true ∧ last = false)
  | .loop _ first visible count => decide (first = true ∧ visible = false ∧ count = 0)

def Verified : Program → Prop
  | .descriptor s tests => tests.isEmpty = false ∧ Before s tests
  | .remove s first done last =>
    s.initial.node prototype = some origin ∧ (origin.own s.key).isSome = first ∧
    ∃ t after, Properties.delete s.initial prototype s.key = some (.normal done,t) ∧
      t.node prototype = some after ∧ (after.own s.key).isSome = last ∧
      ∀ k, k ≠ s.key → after.own k = origin.own k
  | .loop s first visible n =>
    s.initial.node prototype = some origin ∧ (origin.own s.key).isSome = first ∧
    origin.own s.key = some s.descriptor ∧ s.descriptor.enumerable = visible ∧
    ¬ Properties.Enumerates s.initial prototype s.key ∧
    ∀ xs, (∀ x, x ∈ xs → Properties.Enumerates s.initial prototype x) → visits s.key xs = n

theorem verified (hit : check p = true) : Verified p := by
  cases p with
  | descriptor s tests =>
    rw [check,Bool.and_eq_true,Bool.not_eq_true'] at hit
    exact ⟨hit.1,RegexpFlagProperty.before s hit.2⟩
  | remove s a b c =>
    obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true hit
    obtain ⟨node,prop,_⟩ := nodes s
    obtain ⟨deleted,newState,absent⟩ := Properties.delete_present node prop rfl
    refine ⟨node,?_,_,_,deleted,newState,?_,fun _ ne => origin.own_erase_other ne⟩
    · rw [prop]; rfl
    · rw [absent]; rfl
  | loop s a b n =>
    obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true hit
    obtain ⟨node,prop,_⟩ := nodes s
    refine ⟨node,?_,prop,rfl,hidden node prop rfl,count_zero node prop rfl⟩
    rw [prop]
    rfl

end JsProof.Test262.RegexpFlagDescriptor

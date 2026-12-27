import Test262SpeciesPropertyRead

/-! The descriptor interpreter sees the same heap nodes, locals and
array identities as the method interpreter. Its observable operations
here touch only own data index zero on newly allocated ordinary objects
or arrays and fresh scalar-valued descriptor literals. It never dispatches
a user getter or Proxy. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesProperties
open Objects

def project (h : Realm) : Store :=
  ⟨h.nodes,{locals := h.extra.names,arrays := h.extra.arrays}⟩

theorem same_store (h : Realm) (id : ObjectId) :
    (project h).node id = h.node id ∧ (project h).extra.arrays = h.extra.arrays ∧
    (project h).extra.locals = h.extra.names := ⟨rfl,rfl,rfl⟩

def receiver (c : Constructor) := c.returnedArray.getD "this"

def setupStore (h : Realm) (i : ObjectId) (c : Constructor) : Store :=
  DescriptorScripts.bindName (project h) (receiver c) (.object i)

def propertyCall (c : Constructor) : Expr :=
  .apply (.define false) (.name (receiver c)) c.definition.key c.definition.attrs

def install (h : Realm) (i : ObjectId) (c : Constructor) : Option Realm := do
  let (.normal (.object id),after) ← DescriptorScripts.eval (setupStore h i c) (propertyCall c) | none
  guard (decide (id = i) && !after.extra.invalid && decide (after.extra.arrays = h.extra.arrays))
  return {h with nodes := after.nodes}

def Installed (h : Realm) (i : ObjectId) (c : Constructor) (t : Realm) : Prop :=
  ∃ after, DescriptorScripts.eval (setupStore h i c) (propertyCall c) = some (.normal (.object i),after) ∧
    after.extra.invalid = false ∧ after.extra.arrays = h.extra.arrays ∧ t = {h with nodes := after.nodes}

theorem install_iff {h t : Realm} {i : ObjectId} {c : Constructor} :
    install h i c = some t ↔ Installed h i c t := by
  constructor
  · intro ok
    obtain ⟨⟨tag,after⟩,run,rest⟩ := Assign.bind_some_iff.mp ok
    cases tag with
    | normal v =>
      cases v with
      | object j =>
        obtain ⟨good,eq⟩ := DescriptorScripts.guard_then.mp rest
        rw [Bool.and_eq_true,Bool.and_eq_true] at good
        have idEq : j = i := of_decide_eq_true good.1.1
        have clean : after.extra.invalid = false := by
          have neg := good.1.2
          cases b : after.extra.invalid with
          | false => rfl
          | true => rw [b] at neg;cases neg
        have unchanged : after.extra.arrays = h.extra.arrays := of_decide_eq_true good.2
        cases idEq
        cases eq
        exact ⟨after,run,clean,unchanged,rfl⟩
      | _ => cases rest
    | _ => cases rest
  · rintro ⟨after,run,clean,unchanged,rfl⟩
    refine Assign.bind_some_iff.mpr ⟨_,run,?_⟩
    refine DescriptorScripts.guard_then.mpr ⟨?_,rfl⟩
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,
      by rw [clean];rfl⟩,decide_eq_true unchanged⟩

theorem Installed.same_nodes {h t : Realm} {i : ObjectId} {c : Constructor}
    (ok : Installed h i c t) :
    ∃ after, DescriptorScripts.eval (setupStore h i c) (propertyCall c) = some (.normal (.object i),after) ∧
      after.nodes = t.nodes ∧ after.extra.arrays = t.extra.arrays ∧ t.extra = h.extra := by
  obtain ⟨after,run,_,arrays,rfl⟩ := ok
  exact ⟨after,run,rfl,arrays,rfl⟩

def verification (result : String) (p : Property) : DescriptorScripts.Statement :=
  .verify (.name result) p.key p.attrs false

def verify (h : Realm) (result : String) (p : Property) : Option Store :=
  DescriptorScripts.step false true (project h) (verification result p)

def Verified (h : Realm) (result : String) (p : Property) (t : Store) : Prop :=
  DescriptorScripts.Verified (project h) (.name result) p.key p.attrs false t ∧ t.extra.invalid = false

theorem verify_iff {h : Realm} {t : Store} {result : String} {p : Property} :
    verify h result p = some t ↔ Verified h result p t := by
  rw [verify,DescriptorScripts.step_iff,DescriptorScripts.Acts,verification,DescriptorScripts.StatementRule]
  exact ⟨fun ok => ⟨ok.1.2,ok.2⟩,fun ok => ⟨⟨rfl,ok.1⟩,ok.2⟩⟩

theorem Verified.both_modes {h : Realm} {t : Store} {result : String} {p : Property}
    (ok : Verified h result p t) (strict : Bool) :
    DescriptorScripts.step strict true (project h) (verification result p) = some t := by
  rw [DescriptorScripts.step_iff,DescriptorScripts.Acts,verification,DescriptorScripts.StatementRule]
  exact ⟨⟨rfl,ok.1⟩,ok.2⟩

end JsProof.Test262.SpeciesProperties

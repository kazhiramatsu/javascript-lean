import Test262ClassBindings

/-!
The lexical class binding survives arbitrary successful traces in
the fragment, including outer writes, static fields and a caught abrupt
completion. This invariant is independent of the asserted values.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBindings
open Values Objects

structure Stable (s t : State) : Prop where
  name : t.inner = s.inner
  ready : t.ready = s.ready
  methods : t.methods = s.methods

variable {s t u : State} {x : String} {v : V} {r : Boundary}

theorem Stable.refl (s : State) : Stable s s := ⟨rfl,rfl,rfl⟩

theorem Stable.trans (first : Stable s t) (second : Stable t u) : Stable s u :=
  ⟨second.name.trans first.name,second.ready.trans first.ready,second.methods.trans first.methods⟩

theorem Stable.bound (ok : s.bind x v = some t) : Stable s t := by
  obtain ⟨_,_,rfl,_⟩ := ClassBindings.bound ok
  exact ⟨rfl,rfl,rfl⟩

theorem Stable.written {l} (ok : write s l x v = some t) : Stable s t := by
  rw [write] at ok
  obtain ⟨_,_,ok⟩ := Defaults.splitBind ok
  exact Stable.bound ok

theorem Trace.stable {d l cs} (trace : Trace d l s cs r) : Stable s r.state := by
  induction trace with
  | done | raise => exact Stable.refl _
  | assign _ changed _ ih => exact (Stable.written changed).trans ih

theorem Initialized.stable {d m} (ok : Initialized d s m r) : Stable s r.state := by
  cases ok with
  | method | hidden => exact ⟨rfl,rfl,rfl⟩
  | block proof => exact proof.stable
  | @field e value dest next k seen saved =>
    have equal : Stable s next := by
      cases dest with
      | none => cases saved; exact Stable.refl _
      | some _ => exact Stable.written saved
    exact ⟨equal.name,equal.ready,equal.methods⟩

theorem Sequence.stable {d ms} (ok : Sequence d s ms r) : Stable s r.state := by
  induction ok with
  | done => exact Stable.refl _
  | next done _ ih => exact done.stable.trans ih
  | stop abrupt => exact abrupt.stable

theorem Completed.stable {d} (ok : Completed d r s) : Stable r.state s := by
  cases ok with
  | published | localClass => exact ⟨rfl,rfl,rfl⟩
  | caught _ saved => exact Stable.bound saved

theorem Stable.invoked {path} (ok : Path.invoke s path = some (.value v,t)) : Stable s t := by
  rw [Path.invoke] at ok
  obtain ⟨⟨region,body⟩,_,ok⟩ := Defaults.splitBind ok
  cases body with
  | read x =>
    change (s.get region x >>= fun a => some (a,s)) = _ at ok
    obtain ⟨_,_,ok⟩ := Defaults.splitBind ok
    cases ok; exact Stable.refl _
  | write x a =>
    change s.set region x (.scalar a) = _ at ok
    rw [State.set] at ok
    split at ok
    · cases h : s.ready <;> rw [h] at ok <;> cases ok
    · obtain ⟨_,changed,ok⟩ := Defaults.splitBind ok
      cases ok
      exact Stable.bound changed

theorem Observed.stable {p entry} (ok : Observed s p entry) : Stable s entry.state := by
  cases ok with
  | same | throws => exact Stable.refl _
  | alias _ saved | write saved => exact Stable.bound saved
  | call hit => exact Stable.invoked hit

theorem AllObserved.stable {ps result} (ok : AllObserved s ps result) : Stable s result.final := by
  induction ok with
  | done => exact Stable.refl _
  | next head _ ih => exact head.stable.trans ih

theorem Executed.final {d r} (ok : Executed d r) :
    r.result.final.inner = d.form.inner ∧ r.result.final.ready = true ∧
      r.result.final.methods = methodTable d.members := by
  have final := (ok.evaluated.stable.trans ok.completed.stable).trans ok.observed.stable
  obtain ⟨_,_,_,_,names,ready,installed⟩ := ok.initialized
  exact ⟨final.name.trans names,final.ready.trans ready,final.methods.trans installed⟩

theorem Executed.retained {d r} (ok : Executed d r) (name : d.form.inner = some x)
    (value : Datum) :
    (Closure.mk .inside (.read x)).invoke r.result.final =
      some (.value .constructor,r.result.final) ∧
    (Closure.mk .inside (.write x value)).invoke r.result.final =
      some (.typeError,r.result.final) :=
  immutable (ok.final.1.trans name) ok.final.2.1 value
end JsProof.Test262.ClassBindings

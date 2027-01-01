import JSiteReachSupply

/-!
An old environment may lose or replace bindings. Its outer object
link and the flag governing implicit this are immutable. The guarded
declaration update can apply only if the current cell is declarative.
-/
namespace JsProof.JSCert.Typed.Reach
open Concrete Total Total.Heap
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

def Edited (old next : T) : Prop :=
  next = old ∨ old.tag = "env_record_decl" ∧ ∃ d, next = envDecl d

/-- A raw intermediate input can contain earlier completions. Their
`Later` contract preserves allocation and the global environment but it
does not compare other environment cells. Source-level starts permit
watching every key of the initial frame. -/
structure Watch where
  root : T
  keys : T → Prop

def Watch.global (s : T) : Watch := ⟨s,fun k => k = globalEnv⟩
def Watch.all (s : T) : Watch := ⟨s,fun _ => True⟩

instance : Coe T Watch := ⟨Watch.global⟩

def Editing (base : Watch) (s : T) : Prop :=
  ∀ k, base.keys k → Bound (base.root.atN 1) k →
    Edited (getKey (base.root.atN 1) k) (getKey (s.atN 1) k)

variable {base : Watch} {s t x y z l c d a b : T}

theorem Edited.tag (h : Edited x y) : y.tag = x.tag := by
  rcases h with rfl|⟨tag,_,rfl⟩
  · rfl
  · exact tag.symm

theorem Edited.trans (h : Edited x y) (k : Edited y z) : Edited x z := by
  rcases k with rfl | ⟨tag,fresh⟩
  · exact h
  · exact .inr ⟨h.tag.symm.trans tag,fresh⟩

theorem Edited.cell (h : Edited (envObj a b) y) : y = envObj a b := by
  rcases h with eq|⟨bad,_⟩
  · exact eq
  · exact (by decide : "env_record_object" ≠ "env_record_decl") bad |>.elim

theorem Edited.bindings (h : Edited (envDecl d) y) : ∃ d', y = envDecl d' := by
  rcases h with eq|⟨_,yes⟩
  · exact ⟨_,eq⟩
  · exact yes

theorem Editing.refl (base : Watch) : Editing base base.root := fun _ _ _ => Or.inl rfl

theorem Editing.ofLater (ready : Invariant.StateOK s) (next : Invariant.StateOK t) :
    Editing (Watch.global s) t := by
  intro k watched _
  change k = globalEnv at watched
  subst k
  exact .inl (next.global.trans ready.global.symm)

theorem Editing.transport (h : Editing base s) (same : t.atN 1 = s.atN 1) : Editing base t := by
  intro k watched seen
  rw [same]
  exact h k watched seen

theorem Editing.trans (h : Editing base s) (k : Editing ⟨s,base.keys⟩ t)
    (preserved : ∀ l, Bound (base.root.atN 1) l → Bound (s.atN 1) l) : Editing base t :=
  fun l watched prior => (h l watched prior).trans (k l watched (preserved l prior))

theorem Editing.change {l v : T} (h : Editing base s)
    (unique : UniqueKeys (s.atN 1)) (written : t.atN 1 = putKey (s.atN 1) l v)
    (step : Bound (base.root.atN 1) l → Edited (getKey (s.atN 1) l) v) : Editing base t := by
  intro k watched seen
  rw [written]
  by_cases eq : k = l
  · subst k
    rw [getKey_put]
    exact (h l watched seen).trans (step seen)
  · rw [getKey_other unique eq]
    exact h k watched seen

end JsProof.JSCert.Typed.Reach

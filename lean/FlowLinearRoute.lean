import FlowLinearPaired

/-! A detailed semantic step can have several witnesses, while
every witness runs the same VM command with the same endpoint. Share
that endpoint at each command and at each list concatenation. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Flow.Linear.Route
variable {S C : Type}

structure Model (S C : Type) where
  run : C → Code S Unit
  step : S → C → S → Prop
  realizes : ∀ {s cmd t}, step s cmd t → Runs machine (run cmd) s () t

def paired (p : Model S C) : Paired.Program S Unit C where
  valid _ _ := True
  step s _ cmd t _ := p.step s cmd t
  code := p.run
  projects _ h := p.realizes h

def Path (p : Model S C) (s : S) (xs : List C) (t : S) := Paired.Path (paired p) s () xs t ()

variable {p : Model S C} {s t u : S} {xs ys : List C} {c : C}

theorem nil : Path p s [] t ↔ s = t :=
  ⟨fun h => h.2.1,fun eq => ⟨True.intro,eq,rfl⟩⟩

theorem cons : Path p s (c::xs) t ↔ ∃ u, p.step s c u ∧ Path p u xs t := by
  constructor
  · rintro ⟨_,u,⟨⟩,one,more⟩
    exact ⟨u,one,more⟩
  · rintro ⟨u,one,more⟩
    exact ⟨True.intro,u,(),one,more⟩

theorem append : Path p s (xs ++ ys) t ↔ ∃ u, Path p s xs u ∧ Path p u ys t := by
  constructor
  · intro h
    obtain ⟨u,⟨⟩,first,last⟩ := Paired.append.mp h
    exact ⟨u,first,last⟩
  · rintro ⟨u,first,last⟩
    exact Paired.append.mpr ⟨u,(),first,last⟩

theorem trace (h : Path p s xs t) :
    VM.Trace expansion (VM.start (Series.compile p.run xs) s) (VM.start (.done ()) t) :=
  Paired.trace h

theorem unique (a : Path p s xs t) (b : Path p s xs u) : t = u :=
  Paired.logical_unique a b

end JsProof.Flow.Linear.Route

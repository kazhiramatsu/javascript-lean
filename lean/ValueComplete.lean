import ValueDecision

/- Completeness for the supported value fragment. A suspended prototype
   lookup has no payload and must be checked apart from observations. -/
set_option backward.match.sparseCases false

namespace JsProof.Values

-- On real returns the branch metadata is determined by the value.
def Output.Canonical : Output Datum → Prop
  | .ret v t n => v.out = .ret v t n
  | _ => True

private def restore : Option Datum → Output Datum
  | some v => v.out
  | none => .typeError

private theorem restore_observe {o : Output Datum} (iso : o.isolated = true)
    (ok : o.Canonical) : restore (observe o) = o := by
  cases o with
  | ret => exact ok
  | typeError => rfl
  | prototype => cases iso

theorem observe_injective {a b : Output Datum} (ia : a.isolated = true) (ib : b.isolated = true)
    (ha : a.Canonical) (hb : b.Canonical) (eq : observe a = observe b) : a = b := by
  rw [← restore_observe ia ha, ← restore_observe ib hb, eq]

theorem read_canonical (x : Datum) (a : Atom) : (x.read a).Canonical := by
  cases a with
  | length opt =>
    cases x <;> cases opt <;> first | exact True.intro | exact Eq.refl _
  | unit opt i =>
    cases x with
    | text t =>
      rw [Datum.read]
      cases Text.atUnit t i with
      | none => exact True.intro
      | some => exact Eq.refl _
    | _ => cases opt <;> first | exact True.intro | exact Eq.refl _
  | longer => cases x <;> first | exact True.intro | exact Eq.refl _
  | _ => exact Eq.refl _

theorem eval_canonical (x : Datum) (e : Tree Atom) : ((concrete x).eval e).Canonical := by
  induction e with
  | leaf a => exact read_canonical x a
  | neg e =>
    rw [Interpreter.eval]
    cases (concrete x).eval e <;> first | exact True.intro | exact Eq.refl _
  | bin op a b left right =>
    simp only [Interpreter.eval]
    split
    · exact right
    · exact left
  | cond c a b test yes no =>
    simp only [Interpreter.eval]
    split
    · exact test
    · exact yes
    · exact no

theorem Expect.canonical (post : Expect) (x : Datum) : (post.result x).Canonical := by
  induction post with
  | choose g a b ha hb =>
    rw [result]
    split
    · exact ha
    · exact hb
  | typeError => exact True.intro
  | _ => exact Eq.refl _

theorem Expect.bounded (post : Expect) (s : Shape) : (post.predict s).bounded := by
  induction post with
  | choose g a b ha hb =>
    rw [predict]
    split
    · exact ha
    · exact hb
  | unit i =>
    cases s with
    | text n =>
      rw [predict]
      split
      · exact i.isLt
      · exact True.intro
    | _ => exact True.intro
  | length => cases s <;> exact True.intro
  | _ => exact True.intro

variable {f : Function}

private theorem same_domain {x y : Datum} (hx : Admits f x) (wf : y.WellFormed)
    (eq : y.shape = x.shape) : Admits f y := by
  apply (admits_iff _ _).mpr
  refine ⟨wf,?_⟩
  rw [eq]
  exact ((admits_iff _ _).mp hx).2

private theorem candidate {s : Shape} {xs : List Shape} {y : Datum}
    (hs : s ∈ xs) (hy : y ∈ samples s) : y ∈ xs.flatMap samples := by
  induction hs with
  | head => rw [List.flatMap_cons]; exact List.mem_append_left _ hy
  | tail _ _ ih => rw [List.flatMap_cons]; exact List.mem_append_right _ ih

theorem agrees_samples (ok : f.body.all Atom.supported = true) :
    f.agrees = true ↔ ∀ y ∈ candidates, Admits f y → f.actual y = f.post.result y := by
  constructor
  · exact fun h x _ hx => exec_iff.mp (agrees_sound ok h x hx)
  · intro same
    rw [Function.agrees,Function.every_iff]
    intro x hx
    apply decide_eq_true
    apply (normalize_eq_iff (covers x) (symbolic_bounded _ ok) (f.post.bounded _)).mpr
    intro y hy
    obtain ⟨wf,eq⟩ := sample_valid (covers x) hy
    have h := same y (candidate (covers x) hy) (same_domain hx wf eq)
    rw [Function.actual,eval_exact y ok,Expect.exact,eq] at h
    exact h

-- Agreement quantifies over the admitted inputs. An empty domain
-- satisfies this equation but fails the separate nonemptiness test.
theorem agrees_iff (ok : f.body.all Atom.supported = true) :
    f.agrees = true ↔ ∀ x, Admits f x → Exec (concrete x) f.body (f.post.result x) :=
  ⟨agrees_sound ok, fun h => (agrees_samples ok).mpr fun x _ hx => exec_iff.mp (h x hx)⟩

theorem valid_iff (ok : f.body.all Atom.supported = true) :
    Valid f ↔ (∃ x, Admits f x) ∧ f.agrees = true := by
  rw [Valid, agrees_iff ok]

theorem agrees_of_no_mismatch (ok : f.body.all Atom.supported = true)
    (iso : f.isolated = true) (none : findSample f.mismatch candidates = Option.none) :
    f.agrees = true := by
  apply (agrees_samples ok).mpr
  intro x hx admitted
  have run : Exec (concrete x) f.body (f.actual x) := exec_iff.mpr rfl
  apply observe_injective ((isolated_iff ok).mp iso x admitted _ run)
    (f.post.isolated x) (eval_canonical x f.body) (f.post.canonical x)
  by_cases eq : observe (f.actual x) = observe (f.post.result x)
  · exact eq
  · apply False.elim
    apply no_sample none x hx
    rw [Function.mismatch,Bool.and_eq_true]
    exact ⟨(admits_check _ _).mpr admitted,decide_eq_true eq⟩

theorem isolated_of_no_blocked (ok : f.body.all Atom.supported = true)
    (none : findSample f.blocked candidates = Option.none) : f.isolated = true := by
  rw [Function.isolated,Function.every_iff]
  intro x hx
  obtain ⟨y,hy,wf,eq⟩ := sample_exists (covers x)
  have clean := no_sample none y (candidate (covers x) hy)
  rw [Function.blocked,(admits_check _ _).mpr (same_domain hx wf eq),Bool.true_and,
      Function.actual,isolated_exact y ok,eq] at clean
  rw [Function.forecast]
  cases e : ((symbolic x.shape).eval f.body).isolated with
  | true => rfl
  | false => exact False.elim (clean (by rw [e]; rfl))

theorem analyze_resolved (f : Function) : analyze f ≠ .unresolved := by
  rw [analyze]
  split
  next ok =>
    cases findSample f.admits candidates with
    | none => intro h; cases h
    | some x =>
      dsimp only
      split
      · intro h; cases h
      next different =>
        split
        next clean =>
          cases failure : findSample f.mismatch candidates with
          | none => exact False.elim (different (agrees_of_no_mismatch ok clean failure))
          | some => intro h; cases h
        next external =>
          cases lookup : findSample f.blocked candidates with
          | none => exact False.elim (external (isolated_of_no_blocked ok lookup))
          | some => intro h; cases h
  · intro h; cases h

end JsProof.Values

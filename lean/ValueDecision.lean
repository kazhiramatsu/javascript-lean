import ValueSpec
import ValueEquivalence

/- The positive path universally checks shapes. Concrete samples establish
   nonemptiness and exhibit refutations. A failed equality check alone
   can never be reported as a counterexample. -/
set_option backward.match.sparseCases false

namespace JsProof.Values

-- Only the payload and the exception are public observations. A difference
-- in internal branch flags alone is insufficient to refute a contract.
def observe : Output Datum → Option Datum
  | .ret v _ _ => some v
  | _ => none

def Function.actual (f : Function) (x : Datum) := (concrete x).eval f.body
def Function.forecast (f : Function) (s : Shape) := (symbolic s).eval f.body

def Counterexample (f : Function) (x : Datum) : Prop :=
  Admits f x ∧ Exec (concrete x) f.body (f.actual x) ∧
  (f.actual x).isolated = true ∧ observe (f.actual x) ≠ observe (f.post.result x)

theorem Counterexample.invalid {f x} (h : Counterexample f x) : ¬ Valid f := by
  intro valid
  have same := (exec_iff.mp h.2.1).symm.trans (exec_iff.mp (valid.2 x h.1))
  exact h.2.2.2 (congrArg observe same)

def Function.every (f : Function) (p : Shape → Bool) : Bool :=
  shapes.all fun s => if f.allows s then p s else true

theorem Function.every_iff (f : Function) (p : Shape → Bool) :
    f.every p = true ↔ ∀ x, Admits f x → p x.shape = true := by
  rw [every, checked_all]
  constructor
  · intro h x hx
    have allowed := ((admits_iff f x).mp hx).2
    have ok := h x.shape (covers x)
    rw [ite_eq_left allowed] at ok
    exact ok
  · intro h s hs
    obtain ⟨x, _, wf, eq⟩ := sample_exists hs
    subst s
    cases a : f.allows x.shape with
    | false => rfl
    | true => exact h x ((admits_iff _ _).mpr ⟨wf, a⟩)

def Function.isolated (f : Function) := f.every fun s => (f.forecast s).isolated

theorem isolated_iff {f : Function} (ok : f.body.all Atom.supported = true) :
    f.isolated = true ↔ Pure f := by
  rw [Function.isolated, Function.every_iff]
  constructor
  · intro h x hx o run
    rw [← exec_iff.mp run, isolated_exact x ok]
    exact h x hx
  · intro h x hx
    exact (isolated_exact x ok).symm.trans (h x hx _ (exec_iff.mpr rfl))

def Function.agrees (f : Function) := f.every fun s =>
  decide (normalize s (f.forecast s) = normalize s (f.post.predict s))

theorem agrees_sound {f : Function} (ok : f.body.all Atom.supported = true)
    (checked : f.agrees = true) (x : Datum) (hx : Admits f x) :
    Exec (concrete x) f.body (f.post.result x) := by
  rw [Function.agrees, Function.every_iff] at checked
  have eq := of_decide_eq_true (checked x hx)
  have concreteEq := congrArg (Output.map (Projection.apply x)) eq
  rw [normalize_exact, normalize_exact] at concreteEq
  rw [exec_exact x ok, Expect.exact]
  exact concreteEq

def candidates : List Datum := shapes.flatMap samples

private theorem from_sample {s x} (hs : s ∈ shapes) (hx : x ∈ samples s) : x ∈ candidates := by
  suffices ∀ xs : List Shape, s ∈ xs → x ∈ xs.flatMap samples from this _ hs
  intro xs
  induction xs with
  | nil => intro h; cases h
  | cons y ys ih =>
    intro h
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp h with rfl|tail
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (ih tail)

def findSample (p : Datum → Bool) : List Datum → Option Datum
  | [] => none
  | x :: xs => if p x then some x else findSample p xs

theorem found_sample {p xs x} (h : findSample p xs = some x) : p x = true := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rw [findSample] at h
    cases e : p y with
    | false =>
      rw [e] at h
      exact ih h
    | true =>
      rw [e] at h
      cases h
      exact e

theorem no_sample {p xs} (h : findSample p xs = none) :
    ∀ x ∈ xs, p x ≠ true := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    rw [findSample] at h
    cases e : p y with
    | true => rw [e] at h; cases h
    | false =>
      rw [e] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl|tail
      · intro a; cases e.symm.trans a
      · exact ih h x tail

def Function.admits (f : Function) (x : Datum) := x.wellFormed && f.allows x.shape

theorem admits_check (f : Function) (x : Datum) : f.admits x = true ↔ Admits f x := by
  rw [Function.admits, Bool.and_eq_true, Datum.wellFormed_iff, admits_iff]

theorem empty_domain {f : Function} (h : findSample f.admits candidates = none) :
    ¬ ∃ x, Admits f x := by
  rintro ⟨x, hx⟩
  obtain ⟨y, mem, wf, eq⟩ := sample_exists (covers x)
  apply no_sample h y (from_sample (covers x) mem)
  rw [Function.admits, Bool.and_eq_true, Datum.wellFormed_iff, eq]
  exact ⟨wf, ((admits_iff _ _).mp hx).2⟩

def Function.mismatch (f : Function) (x : Datum) :=
  f.admits x && decide (observe (f.actual x) ≠ observe (f.post.result x))

def Function.blocked (f : Function) (x : Datum) :=
  f.admits x && !(f.actual x).isolated

inductive Verdict where
  | proved (sample : Datum)
  | refuted (input : Datum)
  | blocked (input : Datum)
  | empty
  | unsupported
  | unresolved
  deriving Repr, Lean.ToExpr

def analyze (f : Function) : Verdict :=
  if f.body.all Atom.supported then
    match findSample f.admits candidates with
    | none => .empty
    | some x =>
      if f.agrees then .proved x else
      if f.isolated then
        match findSample f.mismatch candidates with
        | some y => .refuted y
        | none => .unresolved
      else
        match findSample f.blocked candidates with
        | some y => .blocked y
        | none => .unresolved
  else .unsupported

def Claim (f : Function) : Verdict → Prop
  | .proved x => Admits f x ∧ Valid f ∧ Pure f
  | .refuted x => Counterexample f x ∧ Pure f ∧ ¬ Valid f
  | .blocked x => Admits f x ∧ (∃ k, Exec (concrete x) f.body (.prototype k)) ∧ ¬ Pure f
  | .empty => ¬ ∃ x, Admits f x
  | .unsupported => f.body.all Atom.supported ≠ true
  | .unresolved => (∃ x, Admits f x) ∧ f.agrees ≠ true

theorem analyze_sound (f : Function) : Claim f (analyze f) := by
  rw [analyze]
  split
  next ok =>
    cases sample : findSample f.admits candidates with
    | none => exact empty_domain sample
    | some x =>
      have admitted := (admits_check _ _).mp (found_sample sample)
      dsimp only
      split
      next yes =>
        have valid : Valid f := ⟨⟨x, admitted⟩, agrees_sound ok yes⟩
        exact ⟨admitted, valid, valid_pure valid⟩
      next different =>
        have unknown : Claim f .unresolved := ⟨⟨x, admitted⟩, different⟩
        split
        next clean =>
          have isolated := (isolated_iff ok).mp clean
          cases failure : findSample f.mismatch candidates with
          | none => exact unknown
          | some y =>
            have different := found_sample failure
            rw [Function.mismatch, Bool.and_eq_true] at different
            obtain ⟨hy,diff⟩ := different
            have allowed := (admits_check _ _).mp hy
            have run : Exec (concrete y) f.body (f.actual y) := exec_iff.mpr rfl
            have refutes : Counterexample f y :=
              ⟨allowed, run, isolated y allowed _ run, of_decide_eq_true diff⟩
            exact ⟨refutes, isolated, refutes.invalid⟩
        next external =>
          cases lookup : findSample f.blocked candidates with
          | none => exact unknown
          | some y =>
            have hit := found_sample lookup
            rw [Function.blocked, Bool.and_eq_true] at hit
            obtain ⟨hy,stopped⟩ := hit
            refine ⟨(admits_check _ _).mp hy, ?_, fun h => external ((isolated_iff ok).mpr h)⟩
            change (!(f.actual y).isolated) = true at stopped
            cases e : f.actual y with
            | prototype k => exact ⟨k, exec_iff.mpr e⟩
            | _ => rw [e] at stopped; cases stopped
  next no => exact no

end JsProof.Values

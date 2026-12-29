import ObjectPrototypeAPI

/-! ECMA-262 (2025) §§10.1.2, 10.4.7 and 20.1.3.
A realm with one immutable-prototype root and ordinary prototype
operations elsewhere. Only the link is immutable. Extensibility and
other properties of that root are independent. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Prototypes.Change
variable {S : Type}
abbrev Setter (S : Type) := Heap S → ObjectId → Option ObjectId → Option (Outcome S Bool)

def update (root : ObjectId) : Setter S := fun h i p =>
  if i = root then do
    let o ← h.node i
    return (.normal (decide (p = o.prototype)),h)
  else Prototypes.set h i p

inductive Changed (root : ObjectId) (h : Heap S) (i : ObjectId)
    (p : Option ObjectId) : Outcome S Bool → Prop
  | immutable : i = root → h.node i = some o →
      Changed root h i p (.normal (decide (p = o.prototype)),h)
  | ordinary : i ≠ root → Modified h i p out → Changed root h i p out

variable {root i j : ObjectId} {h : Heap S} {o : Object} {p : Option ObjectId}
  {out : Outcome S Bool}

theorem updated (ok : update root h i p = some out) : Changed root h i p out := by
  unfold update at ok
  by_cases same : i = root
  · rw [ite_eq_left same] at ok
    obtain ⟨o,found,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .immutable same found
  · rw [ite_eq_right same] at ok
    exact .ordinary same (set_sound ok)

theorem update_iff (linked : h.Linked) (acyclic : h.Acyclic) (valid : h.Valid p) :
    update root h i p = some out ↔ Changed root h i p out := by
  refine ⟨updated,?_⟩
  intro ok
  cases ok with
  | immutable same found => simp only [update,ite_eq_left same,found];rfl
  | ordinary other step =>
    rw [update,ite_eq_right other]
    exact (Prototypes.set_iff linked acyclic valid).mpr step

theorem root_same (node : h.node root = some o) :
    update root h root o.prototype = some (.normal true,h) := by
  simp only [update,ite_true,node]
  change some (Completion.normal (decide (o.prototype = o.prototype)),h) = _
  rw [decide_eq_true rfl]

theorem root_other (node : h.node root = some o) (ne : p ≠ o.prototype) :
    update root h root p = some (.normal false,h) := by
  simp only [update,ite_true,node]
  change some (Completion.normal (decide (p = o.prototype)),h) = _
  rw [decide_eq_false ne]

theorem Changed.preserves (step : Changed root h i p out) (linked : h.Linked)
    (acyclic : h.Acyclic) (valid : h.Valid p) : out.2.Linked ∧ out.2.Acyclic := by
  cases step with
  | immutable => exact ⟨linked,acyclic⟩
  | ordinary _ step => exact step.preserves linked acyclic valid

theorem Changed.other (step : Changed root h i p out) (ne : j ≠ i) :
    out.2.node j = h.node j := by
  cases step with
  | immutable => rfl
  | ordinary _ step =>
    cases step with
    | same | closed | cycle => rfl
    | change node _ _ _ => exact replace_other node _ ne

theorem Changed.denied (step : Changed root h i p out) (no : out.1 = .normal false) :
    out.2 = h := by
  cases step with
  | immutable => rfl
  | ordinary _ step => cases step <;> first | rfl | cases no

end JsProof.Objects.Prototypes.Change

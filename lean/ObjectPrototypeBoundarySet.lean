import ObjectPrototypeBoundary

/-! Only an ordinary receiver uses this operation. The supplied
predicate classifies [[GetPrototypeOf]] of each proposed ancestor.
The complete graph need not be acyclic across an exotic link. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Prototypes.Boundary
variable {S : Type}

def update (ordinary : Ordinary) : Change.Setter S := fun h i p =>
  match h.node i with
  | none => none
  | some o =>
    if p = o.prototype then some (.normal true,h)
    else if o.extensible then
      match scan ordinary h i p h.nodes.length with
      | none => none
      | some true => some (.normal false,h)
      | some false => some (.normal true,replace h i o p)
    else some (.normal false,h)

inductive Changes (ordinary : Ordinary) (h : Heap S) (i : ObjectId) (p : Option ObjectId) :
    Outcome S Bool → Prop
  | same : h.node i = some o → p = o.prototype →
      Changes ordinary h i p (.normal true,h)
  | closed : h.node i = some o → p ≠ o.prototype → o.extensible = false →
      Changes ordinary h i p (.normal false,h)
  | inspected : h.node i = some o → p ≠ o.prototype → o.extensible = true →
      Follows ordinary h i p h.nodes.length b → Changes ordinary h i p
        (if b then (.normal false,h) else (.normal true,replace h i o p))

variable {ordinary : Ordinary} {h : Heap S} {i : ObjectId} {p : Option ObjectId}
  {out : Outcome S Bool}

theorem changed (ok : update ordinary h i p = some out) : Changes ordinary h i p out := by
  unfold update at ok
  cases node : h.node i with
  | none => rw [node] at ok;cases ok
  | some o =>
    simp only [node] at ok
    by_cases same : p = o.prototype
    · rw [ite_eq_left same] at ok
      cases ok;exact .same node same
    rw [ite_eq_right same] at ok
    by_cases open_ : o.extensible = true
    · rw [ite_eq_left open_] at ok
      cases checks : scan ordinary h i p h.nodes.length with
      | none => rw [checks] at ok;cases ok
      | some b =>
        rw [checks] at ok
        have valid := Changes.inspected node same open_ (scan_iff.mp checks)
        cases b <;> cases ok <;> exact valid
    rw [ite_eq_right open_] at ok
    cases ok
    exact .closed node same (Bool.eq_false_iff.mpr open_)

theorem Changes.frame (step : Changes ordinary h i p out) (other : j ≠ i) :
    out.2.node j = h.node j := by
  cases step with
  | same | closed => rfl
  | @inspected _ b node _ _ _ =>
    cases b
    · exact replace_other node _ other
    · rfl

theorem regular (h : Heap S) (i : ObjectId) (p : Option ObjectId) :
    update (fun _ => true) h i p = Prototypes.set h i p := by
  unfold update Prototypes.set
  rw [scan_ordinary]
  cases h.node i with
  | none => rfl
  | some o =>
    cases walk h i p h.nodes.length with
    | none => rfl
    | some b => cases b <;> rfl

end JsProof.Objects.Prototypes.Boundary

import Test262TemporalOptionsObject

/-!
A trace stops at the exact first error. Unit validation examines
a string already retrieved, and consequently adds no Get event. In this
fragment all successful reads are data-property or missing-property
reads and leave the world unchanged.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalOptions
open Objects Objects.Temporal
open Objects.Temporal.Options (Field Kind Step Group First Decision)
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open Values (Text)

variable {S : Type} {r : Realm} {w t : World S} {i j : ObjectId} {p : Program}
  {q : Request} {x : Text} {strict : Bool}

variable {k : Options.Kind} {lookup : Options.Lookup} {order : List Options.Step} {err : Options.Step} {trace : List Options.Field}

def Access (w : World S) (j : ObjectId) (lookup : Options.Lookup) : Options.Step → Prop
  | .get key => Visible w j lookup key
  | .validate _ _ => True

def logRead (s : Options.Step) (tail : List Options.Field) : List Options.Field :=
  match s with
  | .get key => key :: tail
  | .validate _ _ => tail

inductive ReadTo (w : World S) (j : ObjectId) (k : Options.Kind) (lookup : Options.Lookup) :
    List Options.Step → Options.Step → List Options.Field → Prop where
  | error {s : Options.Step} {ss} :
      Access w j lookup s → s.check k lookup = .outOfRange →
      ReadTo w j k lookup (s::ss) s (logRead s [])
  | next {s : Options.Step} {ss e keys} :
      Access w j lookup s → s.check k lookup = .next → ReadTo w j k lookup ss e keys →
      ReadTo w j k lookup (s::ss) e (logRead s keys)

theorem access (seen : ∀ f, Visible w j lookup f) (s : Options.Step) : Access w j lookup s := by
  cases s with
  | get key => exact seen key
  | validate _ _ => trivial

theorem until_cons (s : Options.Step) :
    Options.untilError k lookup (s::order) =
      logRead s (if s.check k lookup = .next then Options.untilError k lookup order else []) := by
  cases s <;> rfl

theorem readTo (seen : ∀ f, Visible w j lookup f) (h : Options.First k lookup order err) :
    ReadTo w j k lookup order err (Options.untilError k lookup order) := by
  induction h with
  | hit eq =>
    rw [until_cons,eq,ite_eq_right (by decide)]
    exact .error (access seen _) eq
  | more eq _ ih =>
    rw [until_cons,eq,ite_eq_left rfl]
    exact .next (access seen _) eq ih

theorem ReadTo.valid (h : ReadTo w j k lookup order err trace) :
    Options.First k lookup order err ∧ trace = Options.untilError k lookup order := by
  induction h with
  | error _ eq =>
    refine ⟨.hit eq,?_⟩
    rw [until_cons,eq,ite_eq_right (by decide)]
  | next _ eq _ ih =>
    refine ⟨.more eq ih.1,?_⟩
    rw [until_cons,eq,ite_eq_left rfl,ih.2]

theorem ReadTo.unique {err' : Options.Step} {trace' : List Options.Field}
    (h : ReadTo w j k lookup order err trace) (g : ReadTo w j k lookup order err' trace') :
    err = err' ∧ trace = trace' :=
  ⟨h.valid.1.unique g.valid.1,h.valid.2.trans g.valid.2.symm⟩

theorem actual_string {s : Options.Step} (h : ReadTo w j p.kind (p.request.lookup x) p.order s trace)
    (key : s.field = p.request.key) :
    Options.errorAt p.kind (p.request.lookup x) p.order = some s ∧
    p.request.lookup x s.field = some x ∧ s.check p.kind (p.request.lookup x) = .outOfRange := by
  exact ⟨Options.first_error.mpr h.valid.1,by rw [Request.lookup,ite_eq_left key],h.valid.1.invalid⟩

end JsProof.Test262.TemporalOptions

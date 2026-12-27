import Test262SyncEvalParamsFinished

/-!
One fresh run proves the assertions for every permitted initial global slot. A non-arrow in-operator guard requires no own or inherited arguments property. Arrow programs work with any inert old value including an object identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.SyncEvalParams
def Program.observe (p : Program) (g : Global) : Bool :=
  match p with
  | .catches target expected => target.observe expected g
  | .runs a b => a.observe b g

def Program.Expected : Program → Prop
  | .catches target expected => target.Expected expected
  | .runs a b => a.Expected b

def Program.Succeeds (p : Program) : Prop :=
  ∀ g, p.target.before g = true → p.observe g = true

theorem Program.observe_iff (p : Program) (g : Global) :
    p.observe g = true ↔ p.target.before g = true ∧ p.Expected := by
  cases p with
  | catches t error => exact t.observe_iff error g
  | runs a b =>
    change a.observe b g = true ↔ true = true ∧ a.Expected b
    rw [a.observe_iff]
    exact ⟨fun h => ⟨rfl,h⟩,And.right⟩

theorem Program.succeeds_iff (p : Program) : p.Succeeds ↔ p.Expected := by
  constructor
  · exact fun ok => ((p.observe_iff none).mp (ok none (initial p.target))).2
  · exact fun ok g pre => (p.observe_iff g).mpr ⟨pre,ok⟩

def check (required : Modes) (p : Program) : Bool :=
  decide (required = .sloppy) && p.observe none

theorem check_iff {required : Modes} {p : Program} :
    check required p = true ↔ required = .sloppy ∧ p.Succeeds := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq,p.observe_iff,p.succeeds_iff]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,initial p.target,h.2⟩⟩

theorem occupied (f : AsyncEvalParams.Function) (v : Objects.Value)
    (error : AsyncEvalParams.Constructor) :
    (Target.ordinary f).observe error (some v) = false := rfl

end JsProof.Test262.SyncEvalParams

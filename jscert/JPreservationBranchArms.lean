import JPreservationBranchTest
import JPreservationEffect

/-!
The unselected arm of an if statement must be well-formed source,
but it need not terminate or even possess a derivation. The missing
else case produces the empty normal completion of ES5 §12.5.
-/
namespace JsProof.JSCert.Typed.Invariant.Branch
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

def branch (x p q : T) := T.node "stat_if" [x,p,q]
def decision (t : T) (b : Bool) (p q : T) :=
  T.node "stat_if_1" [answer t (flag b),p,q]

inductive Arms (cfg : Input) (t c : T) : Bool → T → T → T → T → Prop where
  | positive {p q u r} : Effect cfg t c p u r → Source (.opt .t_stat) q →
      Has (.opt .t_stat) q → Arms cfg t c true p q u r
  | negative {p q u r} : Source .t_stat p → Has .t_stat p → Effect cfg t c q u r →
      Arms cfg t c false p (present q) u r
  | skip {p} : Source .t_stat p → Has .t_stat p →
      Arms cfg t c false p absent t (result "normal" emptyRV)

variable {cfg : Input} {s c x t p q u r : T} {b : Bool}

theorem optional {q : T} (source : Source .t_stat q) (typed : Has .t_stat q) :
    Has (.opt .t_stat) (present q) :=
  has_op (.group1 .Some_1) (.cons typed .nil) (node_eq r70 (single_ok source.clean))

theorem absent_stat : Has (.opt .t_stat) absent := (@F.None_0 .t_stat).property

theorem Arms.source (a : Arms cfg t c b p q u r) :
    Source .t_stat p ∧ Source (.opt .t_stat) q := by
  cases a with
  | positive selected other _ => exact ⟨selected.source,other⟩
  | negative other _ selected => exact ⟨other,.some selected.source⟩
  | skip other _ => exact ⟨other,.none⟩

theorem Arms.typed (a : Arms cfg t c b p q u r) :
    Has .t_stat p ∧ Has (.opt .t_stat) q := by
  cases a with
  | positive selected _ other => exact ⟨selected.statement,other⟩
  | negative _ other selected => exact ⟨other,optional selected.source selected.statement⟩
  | skip _ other => exact ⟨other,absent_stat⟩

theorem Arms.closed (a : Arms cfg t c b p q u r) (hs : StateOK t) (typed : Has .t_state t) :
    StateOK u ∧ Has .t_state u ∧ Later t u ∧ Result u r := by
  cases a with
  | positive eff _ _ | negative _ _ eff => exact ⟨eff.final,eff.typed,eff.frame,eff.result⟩
  | skip => exact ⟨hs,typed,.refl _,.normal .empty⟩

theorem branch_source (test : Source .t_expr x) (arms : Arms cfg t c b p q u r) :
    Source .t_stat (branch x p q) :=
  .node rfl (.group29 .stat_if_3) r932
    (.args test (.args arms.source.1 (.args arms.source.2 .noArgs)))

theorem branch_typed (test : Test cfg s c x t b) (arms : Arms cfg t c b p q u r) :
    Has .t_stat (branch x p q) :=
  has_op (.group29 .stat_if_3)
    (.cons test.expression (.cons arms.typed.1 (.cons arms.typed.2 .nil)))
    (node_eq r932 (three_ok test.source.clean arms.source.1.clean arms.source.2.clean))

end JsProof.JSCert.Typed.Invariant.Branch

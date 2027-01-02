import FlowEvalPreflightGate
import FlowSeries

/-!
Prepare the source's outer var slots before any request to prevent
extensions. The flag recording that request is assigned through an
existing slot. An absent slot on a non-extensible object cannot be
created by that assignment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalPreflightComposition
open Flow.Linear
open GeneratorMeta (V key num str)
open Objects (Object Descriptor)
open EvalPreflight (Scope Body Shell Destination Verdict ErrorKind Scenario State)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff lift_store declare declare_eq)
variable {s t u : State} {g h : Object} {caller direct strict : Bool} {sc : Scope} {p : Scenario}
  {d : Destination} {error : ErrorKind} {b : Body} {c : EvalResult.Completion} {v : V}


def global : Projection Object State :=
  projection State.globalObj (fun s g => {s with globalObj := g})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def initial (sh : Shell) : State := {globalObj := EvalPreflight.realm,outer := sh.outer}

def slots := Flow.Series.compile fun name => declare (key name) false

theorem slots_eq (xs : List String) (g : Object) :
    store (slots xs) g = EvalPreflight.prep xs g := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    rw [EvalPreflight.prep]
    exact store_after (declare_eq ..) ih

theorem slots_append {xs ys} :
    Trace (slots (xs ++ ys)) g () h ↔ ∃ m, Trace (slots xs) g () m ∧ Trace (slots ys) m () h :=
  Flow.Series.trace_append

def prevent : Code Object Unit :=
  (modify fun g : Object => {g with extensible := false}).bind fun _ =>
    .read fun after => insist (!after.extensible)
      (EvalObject.put (key "nonExtensible") (.primitive (.flag (!after.extensible))))

theorem prevent_eq (g : Object) :
    store prevent g =
      LexicalDynamic.put {g with extensible := false} (key "nonExtensible") (.primitive (.flag true)) := by
  rw [prevent,store_prefix (modify_eq ..),store_read]
  exact EvalObject.put_eq ..

def prepare (sh : Shell) : Code Object Unit :=
  (slots sh.slots).bind fun _ => if sh.sealed then prevent else .done ()

def enter (sh : Shell) := global.lift id (prepare sh)

theorem enter_eq (sh : Shell) :
    store (enter sh) (initial sh) = EvalPreflight.enter sh := by
  rw [enter,lift_store,prepare,store_then,slots_eq,EvalPreflight.enter]
  dsimp only [initial,global,projection]
  cases EvalPreflight.prep sh.slots EvalPreflight.realm with
  | none => rfl
  | some g =>
    dsimp only [Option.bind,Bind.bind]
    cases sh.sealed with
    | false => rfl
    | true =>
      rw [ite_eq_left rfl,prevent_eq]
      change (LexicalDynamic.put _ _ _).map _ = (LexicalDynamic.put
        {g with extensible := false} (key "nonExtensible") (.primitive (.flag true)) >>= _)
      cases LexicalDynamic.put {g with extensible := false} (key "nonExtensible")
        (.primitive (.flag true)) <;> rfl

theorem enter_iff {sh : Shell} :
    Trace (enter sh) (initial sh) () s ↔ EvalPreflight.enter sh = some s := by
  rw [Trace,store_trace,enter_eq]

end JsProof.Test262.EvalPreflightComposition

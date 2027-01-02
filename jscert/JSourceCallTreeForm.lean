import JSourceCallTreeReject

/-!
There are five possible return functions. An omitted first argument
adds constant undefined to the four unary cases. This calculation only
describes the return value. Both evaluators still run every operand.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallTree
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {source : String} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

variable {q r : Code} {args more : List Code}
  {left right text : Text} {sources : List Text} {j : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {s t : Flow.World}

abbrev Form := Option Param.Form

def apply : Form → Flow.Val → Flow.Val
  | none, _ => .undef
  | some f, x => Param.apply f x

def compose (arg : Form) : Param.Form → Form
  | .keep => arg
  | .constant b => some (.constant b)
  | .clear =>
    match arg with
    | none => none
    | some (.constant _) => some (.constant false)
    | some _ => some .clear

theorem compose_value (arg : Form) (f : Param.Form) (x : Flow.Val) :
    apply (compose arg f) x = Param.apply f (apply arg x) := by
  cases f with
  | keep | constant => rfl
  | clear =>
    cases arg with
    | none => rfl
    | some kind =>
      cases kind with
      | keep => rfl
      | constant bit => cases bit <;> rfl
      | clear => exact (Param.idempotent x).symm

def form : Code → Form
  | .input => some .keep
  | .call p [] => compose none (Param.form p.cmds)
  | .call p (q :: _) => compose (form q) (Param.form p.cmds)

theorem normal (x : Flow.Val) (q : Code) : value x q = apply (form q) x := by
  apply Tree.rec (motive_1 := fun q : Code => value x q = apply (form q) x)
    (motive_2 := fun args => ∀ t ∈ args, value x t = apply (form t) x)
  · rfl
  · intro p args ih
    cases args with
    | nil => rw [form,compose_value]; rfl
    | cons first rest =>
      rw [form,compose_value,← ih first (.head _)]
      rfl
  · intro arg mem; cases mem
  · intro arg rest first tail t mem
    rcases List.mem_cons.mp mem with rfl|inside
    · exact first
    · exact tail t inside

def test : Form → Form → Flow.Val
  | some f, some g => GuardInput.actual (Param.probe f g)
  | _, _ => Flow.flag true

theorem test_cases (a b : Form) : test a b = .undef ∨ test a b = Flow.flag true := by
  cases a with
  | none => exact .inr rfl
  | some f =>
    cases b with
    | none => exact .inr rfl
    | some g => cases f <;> cases g <;> first | exact .inl rfl | exact .inr rfl

theorem separates {a b : Form} (ne : a ≠ b) : apply a (test a b) ≠ apply b (test a b) := by
  cases a with
  | none =>
    cases b with
    | none => exact False.elim (ne rfl)
    | some g => cases g <;> intro eq <;> cases eq
  | some f =>
    cases b with
    | none => cases f <;> intro eq <;> cases eq
    | some g => exact Param.distinguish _ _ (fun eq => ne (congrArg some eq))

theorem different (ne : form q ≠ form r) :
    value (test (form q) (form r)) q ≠ value (test (form q) (form r)) r := by
  rw [normal,normal]
  exact separates ne

theorem form_iff (q r : Code) : form q = form r ↔ ∀ x, value x q = value x r := by
  constructor
  · intro eq x; rw [normal,normal,eq]
  · intro h
    apply Decidable.byContradiction
    exact fun ne => different ne (h _)

end JsProof.JSCert.Source.CallTree

#print axioms JsProof.JSCert.Source.CallTree.compose_value
#print axioms JsProof.JSCert.Source.CallTree.normal
#print axioms JsProof.JSCert.Source.CallTree.test_cases
#print axioms JsProof.JSCert.Source.CallTree.separates
#print axioms JsProof.JSCert.Source.CallTree.different
#print axioms JsProof.JSCert.Source.CallTree.form_iff

import ObjectStringExpression
import Test262StringForm

/-! The receiver and expected expression are evaluated separately
in the same lexical environment. Only a closed string or Boolean
comparison can discharge the assertion. At least one actual method
call is required. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringExpression
open Objects
open Strings (Form)
open Strings.Composition (Term Env Evaluates text)
open Values (Datum Text)

inductive Expected where
  | value (b : Bool)
  | string (x : Term)
  deriving Repr, Lean.ToExpr

inductive Statement where
  | localText (name : String) (x : Term)
  | capture (localName name : String)
  | kind (name : String) (target : Text)
  | same (name : String) (x : Term) (want : Expected)
  deriving Repr, Lean.ToExpr

abbrev Program := List Statement

def Expected.eval (env : Env) : Expected → Option Datum
  | .value b => some (.flag b)
  | .string x => Datum.text <$> x.eval env

inductive Expected.Gives (env : Env) : Expected → Datum → Prop where
  | value : Gives env (.value b) (.flag b)
  | string : Evaluates env x s → Gives env (.string x) (.text s)

theorem expected (ok : Expected.eval env x = some d) : x.Gives env d := by
  cases x with
  | value => cases ok;exact .value
  | string =>
    obtain ⟨_,step,rfl⟩ := Assign.map_some ok
    exact .string (Strings.Composition.evaluates_iff.mp step)

def apply (env : Env) : Statement → Option Env
  | .localText name x => do
    let s ← x.eval env
    return (name,s) :: env
  | .capture _ name => (StringForm.library.method name).map fun _ => env
  | .kind name value => do
    let _ ← StringForm.library.method name
    if value = Assignments.ascii "function" then return env else none
  | .same name x want => do
    let s ← x.eval env
    let m ← StringForm.library.method name
    let observed := m.answer s
    let goal ← want.eval env
    if Harness.same observed goal then return env else none

def Called (m : Form) (s : Text) (d : Datum) :=
  m.Answer s d ∧ ∀ {S : Type} (ops : Strings.Ops S) (h : Heap S),
    Strings.Executes ops h (m.plan (text s) []) ⟨.normal d,h,[.text (text s) (.normal s)]⟩

inductive Applied (env : Env) : Statement → Env → Prop where
  | localText : Evaluates env x s → Applied env (.localText name x) ((name,s) :: env)
  | capture : StringForm.library.method name = some m → Applied env (.capture alias name) env
  | kind : StringForm.library.method name = some m →
      Applied env (.kind name (Assignments.ascii "function")) env
  | same : Evaluates env x s → StringForm.library.method name = some m →
      Called m s d → want.Gives env d → Applied env (.same name x want) env

theorem applied (ok : apply env st = some next) : Applied env st next := by
  cases st with
  | localText =>
    obtain ⟨s,read,rest⟩ := Assign.bind_some_iff.mp ok
    cases rest
    exact .localText (Strings.Composition.evaluates_iff.mp read)
  | capture =>
    obtain ⟨m,hit,rfl⟩ := Assign.map_some ok
    exact .capture hit
  | kind =>
    obtain ⟨m,hit,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next yes => cases yes;cases rest;exact .kind hit
    next => cases rest
  | same =>
    obtain ⟨s,read,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨m,known,tail⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨v,want,rest⟩ := Assign.bind_some_iff.mp tail
    split at rest
    next same =>
      cases rest
      have argument := Strings.Composition.evaluates_iff.mp read
      cases (Harness.same_iff _ _).mp same
      exact .same argument known ⟨Form.answer_iff.mp rfl,
        fun ops h => Strings.Composition.form_exec _ argument.representable ops h⟩ (expected want)
    next => cases rest

def run (env : Env) : Program → Option Env
  | [] => some env
  | s :: ss => (apply env s).bind (fun next => run next ss)

inductive Runs : Env → Program → Env → Prop where
  | empty : Runs env [] env
  | next : Applied env s mid → Runs mid ss last → Runs env (s :: ss) last

theorem executed (ok : run env p = some last) : Runs env p last := by
  induction p generalizing env with
  | nil => cases ok;exact .empty
  | cons s ss ih =>
    obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .next (applied first) (ih rest)

def invoked (p : Program) := p.any (fun s => match s with | .same .. => true | _ => false)
def check (p : Program) := invoked p && (run [] p).isSome
def Verified (p : Program) :=
  StringPosition.library.Specified ∧ StringForm.library.Specified ∧
  invoked p = true ∧ ∃ final, Runs [] p final

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨calls,done⟩ := (Bool.and_eq_true ..).mp ok
  refine ⟨StringPosition.specified,StringForm.specified,calls,?_⟩
  cases hit : run [] p with
  | some final => exact ⟨final,executed hit⟩
  | none => rw [hit] at done;cases done

end JsProof.Test262.StringExpression

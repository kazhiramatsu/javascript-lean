import Test262StringReplaceLibrary

/-! Calls bind their result before assert.sameValue reads it. Each
observation requires its own successful application and an independent
text literal. No check is skipped if the variable is assigned again. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringReplace
open Objects
open Values (Datum Text)

inductive Statement where
  | bind (localName : String) (value : Datum)
  | observe (localName : String) (call : Application) (want : Text)
  | direct (call : Application) (want : Text)
  deriving Repr, Lean.ToExpr

abbrev Program := List Statement

def assign (env : Env) (localName : String) (d : Datum) := (localName,d) :: env

theorem read_updated (env : Env) (localName : String) (d : Datum) :
    lookup (assign env localName d) localName = some d := by
  rw [lookup,assign,List.find?_cons]
  dsimp only
  rw [show (localName == localName) = true from decide_eq_true rfl]
  rfl

theorem read_other {localName other : String} (env : Env) (d : Datum) (different : localName ≠ other) :
    lookup (assign env localName d) other = lookup env other := by
  rw [lookup,assign,List.find?_cons]
  dsimp only
  rw [show (localName == other) = false from decide_eq_false different]
  rfl

def step (env : Env) : Statement → Option Env
  | .bind localName d => some (assign env localName d)
  | .observe localName app want => do
    let s ← app.run env
    let t := assign env localName (.text s)
    if s = want then return t else none
  | .direct app want => do
    let s ← app.run env
    if s = want then return env else none

inductive Step (env : Env) : Statement → Env → Prop where
  | bind : Step env (.bind localName d) (assign env localName d)
  | observe : Applied env a want → lookup (assign env localName (.text want)) localName = some (.text want) →
      Step env (.observe localName a want) (assign env localName (.text want))
  | direct : Applied env a want → Step env (.direct a want) env

theorem stepped (ok : step env stmt = some t) : Step env stmt t := by
  cases stmt with
  | bind => cases ok;exact .bind
  | observe =>
    obtain ⟨s,hit,rest⟩ := Assign.bind_some_iff.mp ok
    dsimp only at rest
    split at rest
    next same => cases same;cases rest;exact .observe (applied hit) (read_updated ..)
    next => cases rest
  | direct =>
    obtain ⟨s,hit,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next same => cases same;cases rest;exact .direct (applied hit)
    next => cases rest

def run (env : Env) : Program → Option Env
  | [] => some env
  | s :: ss => (step env s).bind (fun t => run t ss)

inductive Runs : Env → Program → Env → Prop where
  | done : Runs env [] env
  | next : Step env s t → Runs t ss last → Runs env (s :: ss) last

theorem runs (ok : run env p = some t) : Runs env p t := by
  induction p generalizing env with
  | nil => cases ok;exact .done
  | cons s ss ih =>
    obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .next (stepped first) (ih rest)

def calls (p : Program) := p.any (fun s => match s with | .bind .. => false | _ => true)
def check (p : Program) := calls p && (run [] p).isSome
def Verified (p : Program) := calls p = true ∧ ∃ final, Runs [] p final

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨hit,ok⟩ := (Bool.and_eq_true ..).mp ok
  refine ⟨hit,?_⟩
  cases done : run [] p with
  | some final => exact ⟨final,runs done⟩
  | none => rw [done] at ok;cases ok

end JsProof.Test262.StringReplace

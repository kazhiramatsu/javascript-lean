import Test262ObjectLiteralParse
import Test262ObjectLiteralStep

/-!
Complete Script success covers both the direct definitions and
the independently decoded eval bodies. The free shorthand profile
has an unresolvable reference in a fresh, ordinary harness realm.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLiteral
open Values Objects

structure ResultState where
  final : Store
  events : List Observation
  deriving Repr

def ResultState.before (event : Option Observation) (r : ResultState) : ResultState :=
  match event with
  | none => r
  | some e => {r with events := e :: r.events}

def execute (helper : Bool) (h : Store) : List Statement → Option ResultState
  | [] => some ⟨h,[]⟩
  | s::rest => do
    let (a,event) ← step helper h s
    let tail ← execute helper a rest
    return tail.before event

inductive Run (helper : Bool) : Store → List Statement → ResultState → Prop where
  | nil : Run helper h [] ⟨h,[]⟩
  | cons : Step helper h s (a,event) → Run helper a rest tail →
      Run helper h (s::rest) (tail.before event)

theorem execute_sound {helper h ss r} (ok : execute helper h ss = some r) : Run helper h ss r := by
  induction ss generalizing h r with
  | nil => cases ok; exact .nil
  | cons s ss ih =>
    rw [execute] at ok
    obtain ⟨⟨a,event⟩,first,ok⟩ := Defaults.splitBind ok
    obtain ⟨tail,ran,ok⟩ := Defaults.splitBind ok
    cases ok; exact .cons (step_sound first) (ih ran)

-- The optional callback-local var is allocated before its initializer.
-- Neither that binding nor the harness global environment supplies x.
def missing (localName : Option String) (x : String) : Bool :=
  Realm.scriptIdentifier x && decide (localName ≠ some x)

def Unresolvable (localName : Option String) (x : String) : Prop :=
  Realm.scriptNames.contains x = false ∧ localName ≠ some x

theorem missing_sound {localName x} (ok : missing localName x = true) :
    Unresolvable localName x := by
  rw [missing,Bool.and_eq_true] at ok
  exact ⟨Realm.not_global ok.1,of_decide_eq_true ok.2⟩

def Program.run (helper : Bool) : Program → Option ResultState
  | .statements ss => execute helper (initial ss) ss
  | .missing localName x => do
    guard (ObjectLiteral.missing localName x)
    return ⟨initial [],[.referenceError]⟩

inductive Executed (helper : Bool) : Program → ResultState → Prop where
  | statements : Run helper (initial ss) ss r → Executed helper (.statements ss) r
  | missing : Unresolvable localName x →
      Executed helper (.missing localName x) ⟨initial [],[.referenceError]⟩

theorem executed {helper p r} (ok : Program.run helper p = some r) : Executed helper p r := by
  cases p with
  | statements => exact .statements (execute_sound ok)
  | missing =>
    rw [Program.run] at ok
    obtain ⟨_,absent,ok⟩ := Defaults.splitBind ok
    cases ok; exact .missing (missing_sound (allowed absent))

def Program.check (helper : Bool) (p : Program) : Bool := (p.run helper).isSome

def Program.Success (helper : Bool) (p : Program) : Prop := ∃ r, Executed helper p r

theorem success {helper} {p : Program} (ok : p.check helper = true) : p.Success helper := by
  rw [Program.check] at ok
  cases done : p.run helper with
  | none => rw [done] at ok; cases ok
  | some r => exact ⟨r,executed done⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.Success helper

theorem pass {src header body : String} {ts : Tokens} {p : Program} {helper : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (read : parse ts = some p)
    (ok : p.check helper = true) (strict : Bool) :
    Pass helper strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll bind comment tokens strict,read,success ok⟩
end JsProof.Test262.ObjectLiteral

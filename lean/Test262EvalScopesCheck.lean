import Test262EvalScopesForms

/-!
Authenticate the caller profile and every outer statement. Compare assertions in the actual scope and require the recorded descriptors on return. Every accepted variant has an execution witness and conversely.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalScopes
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken)
open FunctionNew.Read (Reader)
open FunctionAccess (Mode)
open Objects.Compound
open EvalResult (Site Engine)
open GeneratorMeta (hidden flag)

inductive Script where
  | labelled (p : LabelTest)
  | receiver (p : ThisCase)
  | inherited (p : Heritage)
  deriving Lean.ToExpr

structure Program where
  mode : Mode
  test : Script
  deriving Lean.ToExpr

def lex := AsyncFromSync.lexAll

namespace Read

def grammar : Reader Script := fun ts => do
  ((do let (p,tail) ← lookup ts; pure (Script.labelled p,tail)) <|>
   (do let (p,tail) ← heritage ts; pure (Script.inherited p,tail)) <|>
   (do let (p,tail) ← functionReceiver ts <|> globalReceiver ts; pure (Script.receiver p,tail)))

def required : Script → Mode
  | .labelled p =>
    match p.site with
    | .withObject => .sloppy
    | _ => .both
  | .receiver p =>
    if p.call.direct && p.routine then
      if p.undefined then .strict else .sloppy
    else .both
  | .inherited _ => .both

def sameMode : Mode → Mode → Bool
  | .strict,.strict | .sloppy,.sloppy | .both,.both => true
  | _,_ => false

theorem sameMode_iff (a b) : sameMode a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [sameMode]

end Read

def read (m : Mode) (ts : Tokens) : Option Program := do
  let (test,[]) ← Read.grammar ts | none
  guard (Read.sameMode (Read.required test) m)
  pure ⟨m,test⟩

theorem read_iff {m ts p} : read m ts = some p ↔
    Read.grammar ts = some (p.test,[]) ∧ Read.required p.test = m ∧ p.mode = m := by
  constructor
  · intro ok
    obtain ⟨⟨t,tail⟩,parsed,ok⟩ := unpack ok
    cases tail with
    | nil =>
      obtain ⟨_,allowed,ok⟩ := unpack ok
      cases ok
      exact ⟨parsed,(Read.sameMode_iff _ _).mp (ScopeEval.allowed allowed),rfl⟩
    | cons => cases ok
  · rintro ⟨parsed,allowed,rfl⟩
    have permission := (Read.sameMode_iff _ _).mpr allowed
    exact repack parsed (repack (show _ = some () by simp [guard,permission]) rfl)

def execute (caller : Bool) : Script → Option State
  | .labelled p => lookupRun caller p
  | .receiver p => thisRun caller p
  | .inherited p => heritage caller p

def Effects (caller : Bool) (script : Script) (t : State) : Prop :=
  match script with
  | .labelled p => LookupChecked caller p t
  | .receiver p => ThisChecked caller p t
  | .inherited p => Inherited caller p t

theorem execute_iff {caller script t} :
    execute caller script = some t ↔ Effects caller script t := by
  cases script with
  | labelled => exact lookup_iff
  | receiver => exact this_iff
  | inherited => exact heritage_iff

def Observed (caller : Bool) (p : Script) := ∃ t, Effects caller p t

def works (caller : Bool) (p : Script) := (execute caller p).isSome

theorem works_iff (caller : Bool) (p : Script) : works caller p = true ↔ Observed caller p := by
  constructor
  · intro ok
    unfold works at ok
    cases h : execute caller p with
    | none => rw [h] at ok; cases ok
    | some t => exact ⟨t,execute_iff.mp h⟩
  · rintro ⟨t,h⟩
    rw [works,execute_iff.mpr h]
    rfl

def check (p : Program) :=
  match p.mode with
  | .both => works false p.test && works true p.test
  | .sloppy => works false p.test
  | .strict => works true p.test

theorem check_iff (p : Program) :
    check p = true ↔ ∀ strict, p.mode.includes strict = true → Observed strict p.test := by
  obtain ⟨mode,test⟩ := p
  cases mode with
  | both =>
    change (works false test && works true test) = true ↔ ∀ b, true = true → Observed b test
    rw [Bool.and_eq_true,works_iff,works_iff]
    exact ⟨fun ⟨a,b⟩ strict _ => by cases strict; exact a; exact b,
      fun h => ⟨h false rfl,h true rfl⟩⟩
  | strict =>
    change works true test = true ↔ ∀ b, b = true → Observed b test
    rw [works_iff]
    exact ⟨fun h _ mode => by cases mode; exact h,fun h => h true rfl⟩
  | sloppy =>
    change works false test = true ↔ ∀ b, (!b) = true → Observed b test
    rw [works_iff]
    exact ⟨fun h b mode => (by cases b; exact h; cases mode),fun h => h false rfl⟩

end JsProof.Test262.EvalScopes

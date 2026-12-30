import Test262SmSuperSyntaxEval
import Test262Reflexivity

/-!
Both callbacks must raise fresh intrinsic SyntaxErrors with the expected inherited constructor. A failed recognition never supplies an exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperSyntax
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open Classes.Derived (State Env install intrinsic functionPrototype objectPrototype)


def rejectEval (strict : Bool) (s : Text) (h : World) :=
  match call strict s h with
  | some (.syntaxError,_) => true
  | _ => false

theorem rejected_iff {strict s h} :
    rejectEval strict s h = true ↔ call strict s h = some (.syntaxError,h) := by
  unfold rejectEval
  constructor
  · intro hit
    cases read : call strict s h with
    | none => rw [read] at hit;cases hit
    | some r =>
      obtain ⟨c,t⟩ := r
      obtain ⟨_,rfl,rfl⟩ := call_iff.mp read
      rfl
  · intro read;rw [read]

def approved (strict : Bool) (p : Program) :=
  invalidFunction p.constructed && rejectEval strict p.direct (next .syntax HarnessSelf.initial)

structure Execution (strict : Bool) (p : Program) (h t : World) : Prop where
  constructor : FunctionError p.constructed
  first : Checked .syntax h (next .syntax h)
  source : ∃ e, SmClassEval.Parsed p.direct e ∧ Contains e
  direct : EvalResult.Performs (engine site) true ⟨strict,true⟩ (argument p.direct)
    (next .syntax h) .syntaxError (next .syntax h)
  second : Checked .syntax (next .syntax h) t

def Runs (strict : Bool) (p : Program) :=
  ∀ h, Ready h → ∃ t, Execution strict p h t

theorem approved_iff {strict p} : approved strict p = true ↔ Runs strict p := by
  constructor
  · intro ok h ready
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    have found := (call_iff.mp (rejected_iff.mp b)).1
    exact ⟨_,function_iff.mp a,ready.checked _,found,
      EvalResult.perform_iff.mp (call_iff.mpr ⟨found,rfl,rfl⟩),
      (ready.after _).checked _⟩
  · intro ok
    obtain ⟨_,runs⟩ := ok _ SmIntrinsicError.initial
    exact Bool.and_eq_true_iff.mpr ⟨function_iff.mpr runs.constructor,
      rejected_iff.mpr (EvalResult.perform_iff.mpr runs.direct)⟩

theorem Execution.allocations {strict p h t} (run : Execution strict p h t) :
    t.nodes.length = h.nodes.length+2 ∧ t.extra = h.extra ∧
    t.node h.nodes.length = some SmIntrinsicError.Kind.syntax.object ∧
    t.node (h.nodes.length+1) = some SmIntrinsicError.Kind.syntax.object ∧
    ∀ i o, h.node i = some o → t.node i = some o := by
  obtain ⟨len₁,env₁,saved₁⟩ := run.first.effects
  obtain ⟨len₂,env₂,saved₂⟩ := run.second.effects
  exact ⟨by rw [len₂,len₁],env₂.trans env₁,saved₂ _ _ run.first.added,
    by rw [← len₁]; exact run.second.added,fun _ _ hit => saved₂ _ _ (saved₁ _ _ hit)⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs strict p

theorem verified {strict} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved strict p = true) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (loose : approved false p = true) (tight : approved true p = true) :
    ∀ m, Pass m (script m raw) := by
  intro m
  cases m
  · exact verified bind comment tokens parsed loose
  · exact verified bind comment tokens parsed tight

theorem Pass.replay {strict source} (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved strict p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmSuperSyntax

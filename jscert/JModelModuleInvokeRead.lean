import JModelModuleGoalRead
import Test262DynamicInvoke

/-!
Use the scanner that emits a tagged-template interpolation or ellipsis
in one lexical step. Each assertion consumes a prefix of the actual
token stream, and completion demands exhaustion of that stream.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.InvokeRead
open Test262 Test262.DynamicInvoke
open Test262.Runtime (Tokens)
open Flow (Plan Runs System)

variable {W Q R A B : Type} {sys : System W Q R} {s : W}
  {tokenizer : System Tokens A B} {p : Probe} {ps : List Probe} {ts : Tokens}
  {strict : Bool} {src : String}

def ReadAll (sys : System Tokens A B) : Tokens → List Probe → Prop
  | ts,[] => ts = []
  | ts,p :: ps => ∃ rest,
      Runs sys (.action Read.probe "expected an import call or template") ts p rest ∧
      ReadAll sys rest ps

theorem statements_iff : ReadAll tokenizer ts ps ↔ Read.Statements ts ps := by
  constructor
  · induction ps generalizing ts with
    | nil => intro h; cases h; exact .done
    | cons p ps ih =>
      rintro ⟨_,ran,more⟩
      exact .next (Runs.action_iff.mp ran) (ih more)
  · intro h
    induction h with
    | done => rfl
    | next parsed _ more => exact ⟨_,Runs.action_iff.mpr parsed,more⟩

def Source (sys : System W Q R) (s : W) (tokenizer : System Tokens A B)
    (strict : Bool) (src : String) (ps : List Probe) :=
  ps ≠ [] ∧ ∃ ts, Runs sys (GoalRead.readAs (Scan.tokens strict) some src) s ts s ∧
    ReadAll tokenizer ts ps

theorem source_iff : Source sys s tokenizer strict src ps ↔ Read.Parsed strict src ps := by
  constructor
  · rintro ⟨ne,ts,lex,body⟩
    have scanned := (GoalRead.read_iff.mp lex).1
    rw [show (Scan.tokens strict src >>= some) = Scan.tokens strict src from
      by cases Scan.tokens strict src <;> rfl] at scanned
    exact ⟨ne,ts,scanned,Scan.complete scanned,statements_iff.mp body⟩
  · intro h
    obtain ⟨ts,lex,_,body⟩ := h.sourceTokens
    exact ⟨h.nonempty,ts,GoalRead.read_iff.mpr ⟨by rw [lex]; rfl,rfl⟩,statements_iff.mpr body⟩

end JsProof.JSCert.Registered.InvokeRead

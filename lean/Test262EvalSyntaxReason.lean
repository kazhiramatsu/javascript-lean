import Test262EvalResultTransfer
import Test262JumpEvalRealm

/-!
Only established early errors become a SyntaxError. Script starts without jump or return targets. The line before ++ forces ASI, leaving a prefix increment at EOF with no operand. An otherwise complete for head lacks the required body at EOF. A failure of the scanner never suffices.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalSyntax
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take finish tight textToken numberToken)
open EvalResult (Site Engine Performs)
open JumpEval (realm allocateError)
open GeneratorMeta (World poisonCall)

inductive Jump where
  | next | exit | leave
  deriving DecidableEq, Lean.ToExpr

structure Context where
  iteration : Bool := false
  switchBlock : Bool := false
  functionBody : Bool := false

def Context.allows (c : Context) : Jump → Bool
  | .next => c.iteration
  | .exit => c.iteration || c.switchBlock
  | .leave => c.functionBody

def evalScript (_caller : Context) : Context := {}

theorem no_outer_target (caller : Context) (j : Jump) :
    (evalScript caller).allows j = false := by cases j <;> rfl

theorem lexical_only :
    (Context.mk true false false).allows .next = true ∧
    (Context.mk false true false).allows .exit = true ∧
    (Context.mk false false true).allows .leave = true := ⟨rfl,rfl,rfl⟩

inductive Candidate where
  | jump (j : Jump)
  | update (initial : Nat) (line : Bool)
  | forHead
  deriving DecidableEq

inductive Violation (c : Context) : Candidate → Prop
  | escaped (h : c.allows j = false) : Violation c (.jump j)
  | operandMissing : Violation c (.update n true)
  | statementMissing : Violation c .forHead

def rejected (c : Context) : Candidate → Bool
  | .jump j => !(c.allows j)
  | .update _ line => line
  | .forHead => true

theorem rejected_iff (c : Context) (candidate : Candidate) :
    rejected c candidate = true ↔ Violation c candidate := by
  constructor
  · intro h
    cases candidate with
    | jump j =>
      apply Violation.escaped
      cases v : c.allows j
      · rfl
      · rw [rejected,v] at h; cases h
    | update n line => cases line <;> cases h; exact .operandMissing
    | forHead => exact .statementMissing
  · intro h
    cases h with
    | escaped missing => rw [rejected,missing]; rfl
    | operandMissing | statementMissing => rfl

def recognize : Tokens → Option Candidate
  | ⟨.word "continue",_⟩ :: ts => if JumpEval.endStatement ts then some (.jump .next) else none
  | ⟨.word "break",_⟩ :: ts => if JumpEval.endStatement ts then some (.jump .exit) else none
  | ⟨.word "return",_⟩ :: ts => if JumpEval.endStatement ts then some (.jump .leave) else none
  | [⟨.word "x",_⟩,⟨.eq,_⟩,⟨.number n,_⟩,⟨.semi,_⟩,⟨.word "x",_⟩,⟨.increment,line⟩] =>
    some (.update n line)
  | [⟨.word "for",_⟩,⟨.lp,_⟩,⟨.semi,_⟩,⟨.word "false",_⟩,⟨.semi,_⟩,⟨.rp,_⟩] =>
    some .forHead
  | _ => none

def diagnose (text : Text) : Option Candidate := do
  let ts ← AnnexConflict.rescan text
  let q ← recognize ts
  guard (rejected {} q)
  pure q

def Evidence (caller : Context) (text : Text) (q : Candidate) :=
  ∃ ts, AnnexConflict.Recovered text ts ∧ recognize ts = some q ∧ Violation (evalScript caller) q

theorem evidence {text q} (ok : diagnose text = some q) (caller : Context) :
    Evidence caller text q := by
  obtain ⟨ts,tokens,ok⟩ := unpack ok
  obtain ⟨p,hit,ok⟩ := unpack ok
  obtain ⟨_,bad,ok⟩ := unpack ok
  cases ok
  exact ⟨ts,AnnexConflict.rescan_sound tokens,hit,(rejected_iff _ _).mp (ScopeEval.allowed bad)⟩

def decode (text : Text) : Option (EvalResult.Decoded Empty) := do
  let _ ← diagnose text
  pure .syntaxError

def engine (S : Type) : Engine Empty S :=
  ⟨decode,fun _ _ x => nomatch x⟩

theorem perform_iff {S : Type} (s : S) (site : Site) (text : Text) :
    EvalResult.perform (engine S) true site (.primitive (.text text)) s =
      some (.syntaxError,s) ↔ ∃ q, diagnose text = some q := by
  constructor
  · intro ok
    cases h : diagnose text with
    | some q => exact ⟨q,rfl⟩
    | none =>
      have eq : (engine S).parse text = none := by
        change decode text = none
        rw [decode,h]
        rfl
      unfold EvalResult.perform at ok
      obtain ⟨_,_,ok⟩ := unpack ok
      obtain ⟨p,got,_⟩ := unpack ok
      rw [eq] at got
      cases got
  · rintro ⟨q,bad⟩
    exact EvalResult.parsesInvalid site s (repack bad rfl)

theorem no_execution {S : Type} {s : S} {site text c t}
    (h : Performs (engine S) true site (.primitive (.text text)) s c t) :
    c = .syntaxError ∧ t = s ∧ ∃ q, diagnose text = some q := by
  have call := EvalResult.perform_iff.mpr h
  unfold EvalResult.perform at call
  obtain ⟨_,_,call⟩ := unpack call
  obtain ⟨p,hit,call⟩ := unpack call
  obtain ⟨q,bad,hit⟩ := unpack hit
  cases hit
  cases call
  exact ⟨rfl,rfl,q,bad⟩

end JsProof.Test262.EvalSyntax

import Test262AsiLex

/-!
ECMA-262 §12.10.1, for the closed Script grammar. A line terminator
only admits insertion once all continuations have been excluded. Neither
a missing loop separator nor a missing empty statement may be inserted.
The do-while exception is available only after the right parenthesis.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Asi
open Values
open JsProof.Test262.Runtime (Token Lexeme)

inductive Context where
  | expression | uninitialized | restricted | afterDo | mandatory
  deriving DecidableEq, Lean.ToExpr

inductive End where
  | written | atEnd | rightBrace | lineBreak | doWhile
  deriving DecidableEq, Lean.ToExpr

def continues : Lexeme → Bool
  | .plus | .minus | .star | .eq | .addEq | .same | .both | .lp | .lb
  | .comma | .dot | .arrow => true
  | .word s => ["in","instanceof","&","<=","!=="].contains s
  | _ => false

def Context.allowsLine : Context → Lexeme → Bool
  | .expression,k => !continues k
  | .uninitialized,.comma | .uninitialized,.eq => false
  | .uninitialized,_ | .restricted,_ => true
  | _,_ => false

def finish (c : Context) : Reader End := fun ts =>
  match ts with
  | ⟨.semi,_⟩ :: rest => some (.written,rest)
  | _ => if c == .mandatory then none else
    match ts with
    | [] => some (.atEnd,[])
    | ⟨.rc,_⟩ :: _ => some (.rightBrace,ts)
    | ⟨k,line⟩ :: _ =>
      if c == .afterDo then some (.doWhile,ts)
      else if line && c.allowsLine k then some (.lineBreak,ts)
      else none

inductive Ended (c : Context) : Tokens → End → Tokens → Prop where
  | written : Ended c (⟨.semi,b⟩::t) .written t
  | atEnd : c ≠ .mandatory → Ended c [] .atEnd []
  | rightBrace : c ≠ .mandatory → Ended c (⟨.rc,b⟩::t) .rightBrace (⟨.rc,b⟩::t)
  | doWhile : c = .afterDo → k ≠ .semi → k ≠ .rc →
      Ended c (⟨k,b⟩::t) .doWhile (⟨k,b⟩::t)
  | lineBreak : c ≠ .mandatory → c ≠ .afterDo → k ≠ .semi → k ≠ .rc →
      c.allowsLine k = true →
      Ended c (⟨k,true⟩::t) .lineBreak (⟨k,true⟩::t)

variable {c : Context} {ts us : Tokens} {reason : End}

theorem ended (ok : finish c ts = some (reason,us)) : Ended c ts reason us := by
  unfold finish at ok
  split at ok
  · cases ok; exact .written
  · next notSemi =>
    split at ok
    · cases ok
    · next ordinary =>
      have ne : c ≠ .mandatory := fun eq => ordinary (by simp [eq])
      split at ok
      · cases ok; exact .atEnd ne
      · cases ok; exact .rightBrace ne
      · next k line tail notBrace =>
        have semi : k ≠ .semi := by intro eq; subst k; exact notSemi _ _ rfl
        have brace : k ≠ .rc := by intro eq; subst k; exact notBrace rfl
        split at ok
        · next doStmt =>
          cases ok
          exact .doWhile (by simpa using doStmt) semi brace
        · next other =>
          split at ok
          · next good =>
            cases ok
            obtain ⟨rfl,allowed⟩ := Bool.and_eq_true_iff.mp good
            exact .lineBreak ne (fun eq => other (by simp [eq])) semi brace allowed
          · cases ok

theorem Ended.computed (proof : Ended c ts reason us) : finish c ts = some (reason,us) := by
  cases proof with
  | written => rfl
  | atEnd ne => cases c <;> first | rfl | contradiction
  | rightBrace ne => cases c <;> first | rfl | contradiction
  | @doWhile k _ _ eq ns nb =>
    subst c
    cases k <;> first | rfl | contradiction
  | @lineBreak k _ nm nd ns nb yes =>
    have m : (c == .mandatory) = false := by cases c <;> first | rfl | contradiction
    have d : (c == .afterDo) = false := by cases c <;> first | rfl | contradiction
    cases k <;> first | contradiction | simp only [finish,m,d,yes,Bool.true_and,Bool.false_eq_true,↓reduceIte]

theorem ending_iff : finish c ts = some (reason,us) ↔ Ended c ts reason us :=
  ⟨ended,Ended.computed⟩

theorem mandatory_written (ok : finish .mandatory ts = some (reason,us)) :
    reason = .written ∧ ∃ line, ts = ⟨.semi,line⟩::us := by
  cases ended ok with
  | written => exact ⟨rfl,_,rfl⟩
  | atEnd h | rightBrace h | lineBreak h _ _ _ _ => exact False.elim (h rfl)
  | doWhile h _ _ => cases h

end JsProof.Test262.Asi

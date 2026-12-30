import Test262DateConstants
import Test262AsyncFromSyncSyntax

/-!
The authenticated dateConstants.js helper establishes the calendar environment. The complete sequence evaluates each named reference and each exact integer literal. Negative zero is rejected because SameValue distinguishes it from zero.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessDates
open Objects.Dates
open Values (Number)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open GeneratorMeta (unpack guarded)

abbrev lex := AsyncFromSync.lexAll

abbrev Program := List (String × Int)

def integer : Tokens → Option (Int × Tokens)
  | ⟨.number n,_⟩::t => some (.ofNat n,t)
  | ⟨.minus,_⟩::⟨.number (n+1),_⟩::t => some (.negSucc n,t)
  | _ => none

def assertions : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let ⟨.word name,_⟩::t ← take [.word "assert",.dot,.word "sameValue",.lp] ts | none
    let (value,t) ← integer (← take [.comma] t)
    pure ((name,value)::(← assertions n (← take [.rp,.semi] t)))

def parse := assertions 16

def agrees (x : String × Int) :=
  exact x.2 && decide (DateExpr.lookup DateConstants.expected x.1 = some x.2)

def approved (p : Program) := !p.isEmpty && p.all agrees

inductive Sequence : Program → Prop where
  | done : Sequence []
  | next (get : DateExpr.Evaluated DateConstants.expected ⟨.localVar key,[]⟩ n)
      (literal : DateExpr.Evaluated DateConstants.expected ⟨.literal n,[]⟩ n)
      (exactInt : fromNumber (.ofInt n) = some (.finite n))
      (same : (Number.ofInt n).sameValue (.ofInt n) = true)
      (rest : Sequence ps) : Sequence ((key,n)::ps)

theorem sequence {p : Program} (ok : p.all agrees = true) : Sequence p := by
  induction p with
  | nil => exact .done
  | cons x xs ih =>
    obtain ⟨name,n⟩ := x
    obtain ⟨checked,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨small,test⟩ := Bool.and_eq_true_iff.mp checked
    have found : DateExpr.lookup DateConstants.expected name = some n := of_decide_eq_true test
    have fits : exact n = true := small
    refine .next (DateExpr.evaluated ?_) (DateExpr.evaluated ?_)
      (DateConstants.representable fits) ((Number.sameValue_iff ..).mpr rfl) (ih rest)
    · rw [DateExpr.Expr.eval,DateExpr.Ref.eval,found];rfl
    · rw [DateExpr.Expr.eval,DateExpr.Ref.eval,fits];rfl

def Pass (helper : String) (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧
    DateConstants.Ready helper ∧ approved p = true ∧ Sequence p

theorem verified {helper raw header body : String} {ts p}
    (declared : DateConstants.check helper = true)
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass helper strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,DateConstants.checked declared,
    ok,sequence (Bool.and_eq_true_iff.mp ok).2⟩

end JsProof.Test262.HarnessDates

import Test262FormalPatternsRead
import Test262FormalPatternsGlobal
import Test262StaticArrowRun

/-!
Keep function declarations separate from expression statements. Empty declaration completion preserves the injected strict directive. A successful length assertion instead contributes an explicit undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FormalPatterns
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open Destructuring (Reader Pattern)
open Destructuring.Read (take variableId)
open FunctionNew (Store deny)

inductive Program where
  | functions (ds : List Declaration)
  | checks (qs : List Query)
  deriving Repr, Lean.ToExpr

def parse (ts : Tokens) : Option Program :=
  (many declaration 32 ts).map Program.functions <|> (many test 32 ts).map Program.checks

def good (d : Declaration) := Destructuring.Read.variableName d.1 && d.2.valid

def approved : Program → Bool
  | .functions [] | .checks [] => false
  | .functions (d::ds) => (d::ds).all good && compatible (winners (d::ds))
  | .checks (q::qs) => (q::qs).all Query.check

def emptyResult : List Declaration → Objects.Completion (Option V)
  | [] => .normal none
  | _::ds => StaticArrow.appendValue none (emptyResult ds)

theorem empty_decls (ds : List Declaration) : emptyResult ds = .normal none := by
  induction ds with
  | nil => rfl
  | cons d ds ih => rw [emptyResult,ih];rfl

def completed (strict : Bool) (ds : List Declaration) :=
  StaticArrow.finishScript (StaticArrow.appendValue (StaticArrow.directive strict) (emptyResult ds))

theorem ending (strict : Bool) (ds : List Declaration) :
    completed strict ds = .normal (StaticArrow.expected strict) := by
  rw [completed,empty_decls]
  cases strict <;> rfl

def Observed (strict : Bool) (p : Program) :=
  approved p = true ∧
  match p with
  | .functions ds =>
    ds ≠ [] ∧ (∀ d ∈ ds, good d = true) ∧ Initialized ds ∧
    completed strict ds = .normal (StaticArrow.expected strict)
  | .checks qs =>
    qs ≠ [] ∧ (∀ q ∈ qs, q.Ran) ∧
    StaticArrow.finishScript (StaticArrow.appendValue (StaticArrow.directive strict)
      (.normal (some .undef))) = .normal .undef

theorem each {xs : List α} {judge : α → Bool}
    (ok : xs.all judge = true) : ∀ x ∈ xs, judge x = true := by
  induction xs with
  | nil => intro x empty;cases empty
  | cons x xs ih =>
    obtain ⟨first,later⟩ := Bool.and_eq_true_iff.mp ok
    intro y mem
    cases mem with
    | head => exact first
    | tail _ h => exact ih later _ h

theorem evaluated (strict : Bool) (ok : approved p = true) : Observed strict p := by
  refine ⟨ok,?_⟩
  cases p with
  | functions ds =>
    cases ds with
    | nil => cases ok
    | cons d ds =>
      obtain ⟨all,safe⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨List.cons_ne_nil _ _,each all,initialized safe,ending strict _⟩
  | checks qs =>
    cases qs with
    | nil => cases ok
    | cons q qs =>
      exact ⟨List.cons_ne_nil _ _,fun t mem => query (each ok _ mem),
        StaticArrow.explicit_slot ..⟩


def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,evaluated strict ok⟩

theorem Pass.replay (ok : Pass strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    Destructuring.Scanned false (bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,scanned scan,parsed,run.1⟩

end JsProof.Test262.FormalPatterns

import Test262IdentifierReadCatch
import ObjectArraySearchProbe

/-!
Unreachable diagnostics are parsed with their exact references. Changed expected values reach the comparison and are rejected by the corresponding equality.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IdentifierRead
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
open TopLevel (find)
open NumericGlobals (Store Local)
open Compound.Env (Record)

abbrev lex := WhiteLex.lex

inductive Expected where
  | absent | flag (b : Bool)
  deriving Repr, Lean.ToExpr

def Expected.value : Expected → V
  | .absent => .undef
  | .flag b => .primitive (.flag b)

inductive Program where
  | member (x p n : Expected)
  | abrupt (e : Expected)
  deriving Repr, Lean.ToExpr

def same (v : V) (e : Expected) := ArraySearch.equal .indexOf v e.value
def yes := Objects.Value.primitive (.flag true)

def approved : Program → Bool
  | .member x p n => same .undef x && same .undef p && same yes n
  | .abrupt e => same yes e

def Observed (strict : Bool) (p : Program) : Prop :=
  approved p = true ∧
  match p with
  | .member x prop n =>
    Constructed strict ∧ Created strict ∧
    x.value = .undef ∧ prop.value = .undef ∧ n.value = yes
  | .abrupt e => Caught strict ∧ e.value = yes

theorem equality (e : Expected) :
    (same .undef e = true → e.value = .undef) ∧ (same yes e = true → e.value = yes) := by
  cases e with
  | absent => exact ⟨fun _ => rfl,fun h => Bool.noConfusion h⟩
  | flag b =>
    cases b with
    | true => exact ⟨fun h => Bool.noConfusion h,fun _ => rfl⟩
    | false => exact ⟨fun h => Bool.noConfusion h,fun h => Bool.noConfusion h⟩

theorem evaluated (strict : Bool) (ok : approved p = true) : Observed strict p := by
  refine ⟨ok,?_⟩
  cases p with
  | abrupt e => exact ⟨caught strict,(equality e).2 ok⟩
  | member x prop n =>
    obtain ⟨both,last⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp both
    exact ⟨constructed strict,created strict,(equality x).1 first,(equality prop).1 second,(equality n).2 last⟩

def diagnostic (expr : List Lexeme) (ts : Tokens) : Option Tokens := do
  let t ← Directive.continuation (← take [.word "throw"] ts)
  let (_,t) ← string (← take [.word "new",.word "Test262Error",.lp] t)
  take ([.plus,.lp] ++ expr ++ [.rp,.rp,.semi]) t

def expected : Tokens → Option (Expected × Tokens)
  | ⟨.word "undefined",_,_⟩ :: t => some (.absent,t)
  | ⟨.word "true",_,_⟩ :: t => some (.flag true,t)
  | ⟨.word "false",_,_⟩ :: t => some (.flag false,t)
  | _ => none

def condition (read report : List Lexeme) (ts : Tokens) : Option (Expected × Tokens) := do
  let t ← take ([.word "if",.lp] ++ read ++ [WhiteLex.different]) ts
  let (e,t) ← expected t
  let t ← diagnostic report (← take [.rp,.lc] t)
  return (e,← take [.rc] t)

def member (ts : Tokens) : Option Program := do
  let first : List Lexeme := [.word "this",.dot,.word "x"]
  let second : List Lexeme := [.word "object",.dot,.word "prop"]
  let (x,t) ← condition first first ts
  let t ← take [.word "var",.word "object",.eq,.word "new",.word "Object",.lp,.rp,.semi] t
  let (prop,t) ← condition second second t
  let t ← take [.word "this",.dot,.word "y"] t
  let t ← take [.increment,.semi] (← Directive.continuation t)
  let (n,[]) ← condition [.word "isNaN",.lp,.word "y",.rp] [.word "y"] t | none
  return .member x prop n

def abrupt (ts : Tokens) : Option Program := do
  let t ← take [.word "try",.lc,.word "this",.dot,.word "z",.semi,.word "z",.semi] ts
  let t ← diagnostic [.word "z"] t
  let t ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc] t
  let (e,t) ← condition [.lp,.word "e",.word "instanceof",.word "ReferenceError",.rp] [.word "e"] t
  let [] ← take [.rc] t | none
  return .abrupt e

def parse (ts : Tokens) := member ts <|> abrupt ts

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
    WhiteLex.Scanned false (bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,WhiteLex.scanned scan,parsed,run.1⟩

end JsProof.Test262.IdentifierRead

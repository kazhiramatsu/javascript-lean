import Test262HashbangScriptLex
import Test262DirectiveCall
import Test262EvalResultTransfer

/-!
Eval parses an independent Script. The inherited strictness comes from the call route, never a prepended directive on the nested text. Only the empty program and an exact numeric expression are admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HashbangEval
open JsProof.Values (Text)
open JsProof.Test262.Runtime (Input Lexeme)
open WhiteLex (Tokens Token string take)
open Negative.Header (separator)
open JsProof.Objects.Assign (bind_some_iff)
open Directive (number)
open EvalResult (Site Decoded Engine Performs)

abbrev lex := WhiteLex.lex

def expression : Tokens → Option (Option Nat)
  | [] => some none
  | [⟨.number n,_,_⟩] | [⟨.number n,_,_⟩,⟨.semi,_,_⟩] => some (some n)
  | _ => none

def decode (s : Text) : Option (Option Nat) :=
  if s.all WhiteLex.bmp then
    (HashbangScript.scan (s.flatMap LiteralSpace.utf8)).bind expression
  else none

theorem decoded (ok : decode s = some r) :
    s.all WhiteLex.bmp = true ∧
    ∃ ts, HashbangScript.Scanned (s.flatMap LiteralSpace.utf8) ts ∧ expression ts = some r := by
  unfold decode at ok
  split at ok
  next okBody =>
    obtain ⟨ts,read,hit⟩ := bind_some_iff.mp ok
    exact ⟨okBody,ts,HashbangScript.scanned read,hit⟩
  next => cases ok

def code : Option Nat → Decoded Nat
  | none => .empty
  | some n => .body false n

def engine (S : Type) : Engine Nat S :=
  ⟨fun text => (decode text).map code,fun _ _ n s => some (.normal (number n),s)⟩

def value : Option Nat → Objects.Value
  | none => .undef
  | some n => number n

theorem execute {S : Type} (s : S) (site : Site) (ok : decode src = some r) :
    Performs (engine S) true site (.primitive (.text src)) s (.normal (value r)) s := by
  have parsed : (engine S).parse src = some (code r) := by
    change (decode src).map _ = _
    rw [ok];rfl
  cases r with
  | none => exact Performs.empty (text := src) rfl rfl parsed
  | some n =>
    exact Performs.complete (text := src) (directive := false) (body := n)
      (e := engine S) (site := site) (s := s) (t := s) (strings := true)
      (arg := .primitive (.text src)) (c := .normal (number n)) rfl rfl parsed rfl

structure Check where
  direct : Bool
  src : Text
  expected : Option Nat
  deriving Repr, Lean.ToExpr

def Check.approved (c : Check) := decide (decode c.src = some c.expected)

def Check.Seen (caller : Bool) (c : Check) :=
  let site := Site.mk caller c.direct
  site.strict false = (c.direct && caller) ∧
  c.src.all WhiteLex.bmp = true ∧
  (∃ ts, HashbangScript.Scanned (c.src.flatMap LiteralSpace.utf8) ts ∧
    expression ts = some c.expected) ∧
  ∀ (S : Type) (s : S),
    Performs (engine S) true site (.primitive (.text c.src)) s (.normal (value c.expected)) s

theorem Check.seen (caller : Bool) (ok : Check.approved c = true) : c.Seen caller := by
  have eq := of_decide_eq_true ok
  exact ⟨(by cases c.direct <;> cases caller <;> rfl),
    (decoded eq).1,(decoded eq).2,fun _ s => execute s _ eq⟩

inductive Program where
  | one (a : Check)
  | three (a b c : Check)
  deriving Repr, Lean.ToExpr

def approved : Program → Bool
  | .one a => a.approved
  | .three a b c => a.approved && b.approved && c.approved

def Observed (strict : Bool) (p : Program) : Prop :=
  approved p = true ∧ match p with
  | .one a => a.Seen strict
  | .three a b c => a.Seen strict ∧ b.Seen strict ∧ c.Seen strict

theorem evaluated (strict : Bool) (ok : approved p = true) : Observed strict p := by
  refine ⟨ok,?_⟩
  cases p with
  | one a => exact Check.seen strict ok
  | three a b c =>
    obtain ⟨ab,hc⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ab
    exact ⟨Check.seen strict ha,Check.seen strict hb,Check.seen strict hc⟩

def check (ts : Tokens) : Option (Check × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let (direct,t) ← match take [.word "eval",.lp] t with
    | some rest => some (true,rest)
    | none => do
      let rest ← take [.lp,.number 0,.comma,.word "eval",.rp,.lp] t
      pure (false,rest)
  let (s,t) ← string t
  let (v,t) ← match ← take [.rp,.comma] t with
    | ⟨.word "undefined",_,_⟩::t => some (none,t)
    | ⟨.number n,_,_⟩::t => some (some n,t)
    | _ => none
  let t ← Directive.endLiteral (← take [.rp] t)
  return (⟨direct,s,v⟩,t)

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← check ts
  if t.isEmpty then return .one a
  let (b,t) ← check t
  let (c,[]) ← check t | none
  return .three a b c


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

end JsProof.Test262.HashbangEval

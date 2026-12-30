import Test262GlobalTopRun

/-!
Only a bare this value and the global lookup permit both modes. Implicit assignment and property deletion require the sloppy profile. The nested declarations are checked under strict Script semantics.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalTop
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)

inductive Program where
  | self (expect : Bool)
  | assign (declare : Bool) (n expected : Nat) (erase : Bool)
  | visible (calls : Nat)
  | inner (zone : Region)
  deriving Repr, Lean.ToExpr

def approved (mode : Option Bool) : Program → Bool
  | .self expect => mode.isNone && expect
  | .assign declare n expected erase =>
    decide (mode = some false ∧ n = expected ∧ erase = !declare)
  | .visible calls => mode.isNone && decide (calls = 0)
  | .inner _ => decide (mode = some true)

def required (mode : Option Bool) (strict : Bool) := mode = none ∨ mode = some strict

def Observed (mode : Option Bool) (strict : Bool) (p : Program) : Prop :=
  approved mode p = true ∧ required mode strict ∧
  match p with
  | .self expect =>
    ∀ hooks : Deletion.Hooks Unit Unit, Deletion.Applied hooks strict blank
      (.value (global strict)) (.normal expect,blank)
  | .assign declare n expected erase =>
    strict = false ∧ Assignment declare n ∧ n = expected ∧ erase = !declare
  | .visible calls =>
    Visibility strict ∧ Access strict false calls
  | .inner zone => strict = true ∧ Scoped zone

theorem evaluated (selected : required mode strict) (ok : approved mode p = true) :
    Observed mode strict p := by
  refine ⟨ok,selected,?_⟩
  cases p with
  | self expect =>
    have eq := (Bool.and_eq_true_iff.mp ok).2
    rw [eq]
    exact fun hooks => delete_this strict hooks blank 0
  | assign declare n expected erase =>
    obtain ⟨m,e,d⟩ := of_decide_eq_true ok
    have h : strict = false := by
      rw [m] at selected
      exact Option.some.inj (selected.resolve_left (by intro h;cases h)).symm
    exact ⟨h,assignment declare n,e,d⟩
  | visible calls =>
    have eq : calls = 0 := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
    rw [eq]
    exact ⟨visible strict,(visible strict).2.2.2⟩
  | inner zone =>
    have m : mode = some true := of_decide_eq_true ok
    rw [m] at selected
    exact ⟨Option.some.inj (selected.resolve_left (by intro h;cases h)).symm,strictBlock zone⟩

abbrev lex := WhiteLex.lex

def errorBranch (ts : Tokens) : Option Tokens := do
  let t ← Directive.continuation (← take [.word "throw"] ts)
  let (_,t) ← string (← take [.word "new",.word "Test262Error",.lp] t)
  take [.rp,.semi] t

def expectedDelete (member : Bool) (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "if",.lp,.word "delete",.word "this"] ts
  let t ← if member then take [.dot,.word "x"] t else pure t
  let t ← take [WhiteLex.different] t
  let (expected,t) ← ((take [.word "true",.rp] t).map (true,·)) <|>
    ((take [.word "false",.rp] t).map (false,·))
  if member then
    let t ← errorBranch (← take [.lc] t)
    return (expected,← take [.rc] t)
  return (expected,← errorBranch t)

def deleteCheck (ts : Tokens) : Option Program := do
  if let some (expected,[]) := expectedDelete false ts then return .self expected
  let (declare,t) := match take [.word "var"] ts with
    | some t => (true,t)
    | none => (false,ts)
  let (n,t) ← Directive.assignment "x" t
  let ⟨.number expected,_,_⟩::t ←
    take [.word "if",.lp,.word "this",.dot,.word "x",WhiteLex.different] t | none
  let t ← errorBranch (← take [.rp,.lc] t)
  let (erase,[]) ← expectedDelete true (← take [.rc] t) | none
  return .assign declare n expected erase

def globalLookup (ts : Tokens) : Option Program := do
  let (0,t) ← Directive.variableStatement "callCount" ts | none
  let t ← take [.word "Object",.dot,.word "defineProperty",.lp,.word "this",.comma,
    .word "Symbol",.dot,.word "unscopables",.comma,.lc,.word "get",.colon,
    .word "function",.lp,.rp,.lc,.word "callCount",.addEq,.number 1,.semi,.rc,.rc,.rp,.semi,
    .word "this",.dot,.word "test262",.eq,.word "true",.semi,.word "test262",.semi] t
  let (calls,[]) ← Directive.checkedNumber "callCount" t | none
  return .visible calls

def checkMissing :=
  take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma,
    .word "function",.lp,.rp,.lc,.word "f",.semi,.rc,.rp,.semi]

def innerCheck (ts : Tokens) : Option Program := do
  let t ← checkMissing ts
  let (region,t) ← ((take [.lc] t).map (Region.block,·)) <|> (do
    let u ← take [.word "switch",.lp,.number 1,.rp,.lc] t
    ((take [.word "case",.number 1,.colon] u).map (Region.branch false,·)) <|>
      ((take [.word "default",.colon] u).map (Region.branch true,·)))
  let t ← take [.word "function",.word "f",.lp,.rp,.lc,.rc,.rc] t
  let [] ← checkMissing t | none
  return .inner region

def parse (ts : Tokens) : Option Program :=
  deleteCheck ts <|> globalLookup ts <|> innerCheck ts

def Pass (mode : Option Bool) (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed mode strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved mode p = true) (strict : Bool) (selected : required mode strict) :
    Pass mode strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,evaluated selected ok⟩

theorem Pass.replay (ok : Pass mode strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    WhiteLex.Scanned false (bytes b) ts ∧ parse ts = some p ∧
    approved mode p = true ∧ required mode strict := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,WhiteLex.scanned scan,parsed,run.1,run.2.1⟩

end JsProof.Test262.GlobalTop

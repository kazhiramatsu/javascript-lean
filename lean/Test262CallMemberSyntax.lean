import ObjectCallSequence
import Test262LiteralMethod

/-!
Only one inner expression is admitted in direct eval. Check every UTF-16 unit against the embedded source and re-parse the expression before evaluating it in the surrounding scope. The expression has no declarations and cannot alter strictness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallMember
open Values (Text Datum)
open Objects (Key ObjectId Heap Descriptor Object Outcome)
open Objects.CallSequence (Argument Action Target dispatch reference member single)
open GeneratorMeta (num str key ascii fn unpack repack)
open LiteralMethod (Probe fresh globalId)

abbrev V := Objects.Value
abbrev Tokens := Runtime.Tokens
def lex := LiteralMethod.lex

inductive Definition where
  | decl | expr
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Site where
  | base | nested | outer | missing
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Input where
  | foo | getter (computed : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Request where
  site : Site
  arg : Input
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  foo : Option Definition
  obj : Bool
  accessor : Option Nat
  direct : Option Text
  request : Request
  called : Option Bool
  marks : Option (Option Bool × Option Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Read
open LiteralMethod.Read (take number same whole arrowless close text)

def target (t : Tokens) : Option (Site × Tokens) := do
  match t with
  | ⟨.word "this",_⟩::t => pure (.outer,← take [.dot,.word "bar"] t)
  | _ =>
    match ← take [.word "o",.dot] t with
    | ⟨.word "bar",_⟩::⟨.dot,_⟩::⟨.word "gar",_⟩::t => some (.nested,t)
    | ⟨.word "bar",_⟩::t => some (.base,t)
    | ⟨.word "foo",_⟩::t => some (.missing,t)
    | _ => none

def arg (t : Tokens) : Option (Input × Tokens) := do
  match t with
  | ⟨.word "foo",_⟩::t => pure (.foo,← take [.lp,.rp] t)
  | ⟨.word "o",_⟩::⟨.lb,_⟩::t => pure (.getter true,← take [.str (ascii "bar"),.rb] t)
  | _ => pure (.getter false,← take [.word "o",.dot,.word "bar"] t)

def request (t : Tokens) : Option (Request × Tokens) := do
  let (site,t) ← target t
  let (arg,t) ← arg (← take [.lp] t)
  pure (⟨site,arg⟩,← take [.rp,.semi] t)

def source (units : Text) := String.ofList (units.map Char.ofNat)
def asciiOnly (units : Text) := units.all (fun u => decide (u < 128))

def compiled (units : Text) : Option Request := do
  guard (asciiOnly units)
  guard (decide (ascii (source units) = units))
  let .ok tokens := lex (source units) | none
  let (q,t) ← request tokens
  whole q t

def statement (t : Tokens) : Option (Option Text × Request × Tokens) := do
  match t with
  | ⟨.word "eval",_⟩::t =>
    let (s,t) ← text (← take [.lp] t)
    pure (some s,← compiled s,← take [.rp,.semi] t)
  | _ =>
    let (q,t) ← request t
    pure (none,q,t)

theorem direct {units q} (ok : compiled units = some q) :
    asciiOnly units = true ∧ ascii (source units) = units ∧
    ∃ ts, lex (source units) = .ok ts ∧ request ts = some (q,[]) := by
  obtain ⟨_,valid,ok⟩ := unpack ok
  obtain ⟨_,exactUnits,ok⟩ := unpack ok
  split at ok
  next tokens scanned =>
    obtain ⟨⟨r,tail⟩,done,ok⟩ := unpack ok
    cases tail with
    | nil =>
      cases ok
      exact ⟨GeneratorMeta.guarded valid,of_decide_eq_true (GeneratorMeta.guarded exactUnits),
        tokens,scanned,done⟩
    | _ => cases ok
  next => cases ok
end Read

end JsProof.Test262.CallMember

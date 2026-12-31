import Test262SmTypedSetOffset

/-!
Bind each mode and required harness helper to the accepted spelling. A zero-length target cannot reach the first BigInt conversion through the admitted source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSet
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)



open TryCatch (World)
open TypedArrays
open TypedArrayStates (Layout)
open TypedArrays.Transfer (Context Phase Status)


abbrev lex := SmGeneratorSyntax.lex

inductive Program where
  | negativeOffset (x : Nat)
  | detach (n : Nat) (s : Text)
  deriving Lean.ToExpr

def Program.needsDetach : Program → Bool
  | .negativeOffset _ => false
  | .detach .. => true

def parse : Tokens → Option Program
  | ⟨.word "assert",_⟩::ts => do
    let t ← take [.dot,.word "throws",.lp,.word "RangeError",.comma,.word "function",
      .lp,.rp,.lc,.word "new",.word "Uint8Array",.lp,.rp,.dot,.word "set",.lp,
      .lb,.rb,.comma,.minus] ts
    let (x,t) ← number t
    let [] ← take [.rp,.semi,.rc,.rp,.semi] t | none
    pure (.negativeOffset x)
  | ts => do
    let (n,t) ← number (← take [.word "let",.word "ta",.eq,.word "new",.word "BigInt64Array",.lp] ts)
    let t ← take [.rp,.semi,.word "let",.word "obj",.eq,.lc,
      .word "get",.word "length",.lp,.rp,.lc,.word "$DETACHBUFFER",.lp,.word "ta",
      .dot,.word "buffer",.rp,.semi,.word "return"] t
    let t ← take [.number 1,.semi,.rc,.comma,.number 0,.colon,.lc,
      .word "valueOf",.lp,.rp,.lc,.word "return"] (← tight t)
    let (s,t) ← textToken (← tight t)
    let t ← throws "SyntaxError" (← take [.semi,.rc,.rc,.comma,.rc,.semi] t)
    let [] ← take [.word "ta",.dot,.word "set",.lp,.word "obj",.rp,.rp,.semi] t | none
    pure (.detach n s)

def approved : Program → Bool
  | .negativeOffset x => negative (Number.ofNat x).negate
  | .detach n s => decide (0 < n ∧ n ≤ 4096) && invalid s

def Runs : Program → Prop
  | .negativeOffset x => Cut (Number.ofNat x).negate
  | .detach n s => ErrorPath n s

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  cases p with
  | negativeOffset => exact cut_iff
  | detach =>
    rw [approved,Bool.and_eq_true,decide_eq_true_eq,invalid_iff]
    exact ⟨fun ok => error_path ok.1 ok.2,fun ok => ⟨ok.bounded,ok.invalid⟩⟩

def Pass (host strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ p.needsDetach = host ∧ Runs p

theorem verified {raw header body : String} {ts p} {host : Bool}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (helper : p.needsDetach = host) (ok : approved p = true) (strict : Bool) :
    Pass host strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,helper,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass host strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ p.needsDetach = host ∧
      approved p = true := by
  obtain ⟨ts,p,spelling,read,helper,checked⟩ := ok
  exact ⟨ts,p,spelling,read,helper,approved_iff.mpr checked⟩

end JsProof.Test262.SmTypedSet

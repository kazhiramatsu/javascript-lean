import Test262ModuleAsyncLex
import Test262ModuleExec
import Test262ModuleTreeRead
import TestNegativeModules

/-!
ECMA-262 (2025) §§13.3.10, 16.2.1.11, 27.2. Caller goals for
dynamic import, one-shot control flow, placement of catch relative to
async function and async generator suspensions. There are no competing
imports, observable host timestamps or mutations of built-ins.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleDynamic
open Values

abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

inductive Goal where
  | script (strict : Bool)
  | module
  deriving Repr, DecidableEq

def Goal.lex : Goal → String → Option Tokens
  | .script strict => Runtime.tokenize strict
  | .module => Modules.tokenizeModule

def Goal.annexB : Goal → Bool
  | .script _ => true
  | .module => false

theorem Goal.scanned {g : Goal} {text ts} (h : g.lex text = some ts) :
    Runtime.Lex.Scanned g.annexB true (bytes text) ts := by
  cases g with
  | module => exact Modules.tokenized h
  | script _ => exact Runtime.tokenize_sound h

-- Only the caller can be a Script. Every string request is a Module.
inductive Argument where
  | string (specifier : String)
  | object (thrown : Text)
  deriving Repr, DecidableEq

inductive Assertion where
  | name (expected : String)
  | same (expected : Text)
  | defined
  deriving Repr, DecidableEq

inductive Surround where
  | immediate
  | block (label : Option String)
  | branch (condition onTrue : Bool)
  | repeatOnce (test : Bool)
  | count (init : Nat)
  | ordinary (arrow : Bool)
  deriving Repr, DecidableEq

-- A call to an async function can await the chain internally. With
-- an outer catch, the rejection first crosses an await suspension.
inductive Frame where
  | direct (scope : Surround)
  | inside (waits returns : Bool)
  | outside (generator returns : Bool)
  deriving Repr, DecidableEq

structure Program where
  frame : Frame
  argument : Argument
  test : Assertion
  deriving Repr, DecidableEq

def Surround.entersOnce : Surround → Bool
  | .branch condition onTrue => condition == onTrue
  | .repeatOnce test => !test
  | .count init => init == 0
  | _ => true

def Frame.entersOnce : Frame → Bool
  | .direct scope => scope.entersOnce
  | .inside waits returns => waits || !returns
  | .outside .. => true

theorem count_once {n : Nat} (ok : (Surround.count n).entersOnce = true) :
    n = 0 ∧ n + 1 ≠ 0 := by
  cases n with
  | zero => exact ⟨rfl,Nat.succ_ne_zero _⟩
  | succ => contradiction

theorem branch_taken {v arm : Bool}
    (ok : (Surround.branch v arm).entersOnce = true) : v = arm := by
  cases v <;> cases arm <;> first | rfl | contradiction

end JsProof.Test262.ModuleDynamic

import Test262ErrorSequenceOptions
import Test262ErrorSequenceConvert

/-!
Read the precise conversion methods, ordinary fallbacks, diagnostic throws and independent expected constructor in each assertion. The error path itself cannot evaluate any part of the supplied iterator continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorSequence
open JsProof.Values JsProof.Objects
open Objects.Conversion (toStringKey valueOfKey)
open Objects.ErrorText (messageKey)
open ErrorCause (causeKey hidden)
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GlobalVisibility (take)
open GlobalPrimitive (string message)

def assertTag (name : String) (ts : Tokens) : Option (Bool × Tokens) := do
  let ⟨.word expected,_⟩::rest ← take [.word "assert",.dot,.word "throws",.lp] ts | none
  let b ← match expected with
    | "Test262Error" => some true
    | "TypeError" => some false
    | _ => none
  let ⟨.arrow,false⟩::t ← take [.comma,.lp,.rp] rest | none
  let u ← take [.lc,.word "new",.word "AggregateError",.lp,.lb,.rb,.comma,.word name,.rp,.semi,.rc] t
  return (b,← message u)

def variableName (x : String) : List Lexeme := [.word "var",.word x,.eq]
def method : List Lexeme := [.lp,.rp,.lc]
def exotic : List Lexeme := [.lb,.word "Symbol",.dot,.word "toPrimitive",.rb]
def inactive := exotic ++ [.colon,.word "undefined",.comma]

def throwsHarness (ts : Tokens) : Option Tokens := do
  let ⟨.word "new",false⟩::tail ← take (method ++ [.word "throw"]) ts | none
  take [.word "Test262Error",.lp,.rp,.semi,.rc] tail

def throwsText (name : String) (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.str s,false⟩::tail ← take ([.word name] ++ method ++ [.word "throw"]) ts | none
  return (s,← take [.semi,.rc] tail)

def symbols (ts : Tokens) : Option Program := do
  let (a,t) ← assertTag "case1" (← take [.word "Symbol",.lp,.rp,.semi] ts)
  let ⟨.word "Symbol",false⟩::u ← take (variableName "case2" ++ [.lc] ++ exotic ++ method ++
    [.word "return"]) t | none
  let v ← throwsHarness (← take [.lp,.rp,.semi,.rc,.comma,.word "toString"] u)
  let w ← throwsHarness (← take [.comma,.word "valueOf"] v)
  let (b,[]) ← assertTag "case2" (← take [.rc,.semi] w) | none
  return .symbols a b

def hooksScript (ts : Tokens) : Option Program := do
  let t ← throwsHarness (← take ([.lc] ++ exotic) ts)
  let (s,u) ← throwsText "toString" (← take [.comma] t)
  let (v,w) ← throwsText "valueOf" (← take [.comma] u)
  let (a,more) ← assertTag "case1" (← take [.rc,.semi] w)
  let next ← throwsHarness (← take (variableName "case2" ++ [.lc] ++ inactive ++ [.word "toString"]) more)
  let (same,last) ← throwsText "valueOf" (← take [.comma] next)
  guard (same = v)
  let (b,rest) ← assertTag "case2" (← take [.rc,.semi] last)
  let r ← throwsHarness (← take (variableName "case3" ++ [.lc] ++ inactive ++
    [.word "toString",.colon,.word "undefined",.comma,.word "valueOf"]) rest)
  let (c,[]) ← assertTag "case3" (← take [.rc,.semi] r) | none
  return .hooks ⟨[],[],s,v⟩ a b c

def parse : Tokens → Option Program
  | ts@(⟨.word "var",_⟩::⟨.word "message",_⟩::_) => ordinary ts
  | ts => do
    let rest ← take (variableName "case1") ts
    match rest with
    | ⟨.word "Symbol",_⟩::_ => symbols rest
    | _ => hooksScript rest

def Program.array : Program → Bool
  | .ordered .. => true
  | _ => false

def valid (s : Labels) := Strings.allowed s.message &&
  Strings.allowed s.cause && Strings.allowed s.first && Strings.allowed s.second

theorem permitted {s : Labels} (ok : valid s = true) : Strings.allowed s.message = true := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ok.1.1.1

def passes : Program → Bool
  | .options s => valid s
  | .ordered s want => valid s && decide (want = [s.first,s.second])
  | .symbols a b => decide (a = false ∧ b = false)
  | .hooks s a b c => valid s && decide (a = true ∧ b = true ∧ c = true)

def Runs : Program → Prop
  | .options s => valid s = true ∧ Both s
  | .ordered s want => valid s = true ∧ Pushed s want
  | .symbols a b => (a = false ∧ b = false) ∧ ∀ iter, SymbolFailure iter
  | .hooks s a b c => valid s = true ∧ (a = true ∧ b = true ∧ c = true) ∧ HookFailures s

theorem passes_iff : passes p = true ↔ Runs p := by
  cases p with
  | options s => exact ⟨fun ok => ⟨ok,both s (permitted ok)⟩,And.left⟩
  | ordered s want =>
    rw [passes,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun ⟨ok,eq⟩ => ⟨ok,ordered _ (permitted ok),eq⟩,fun ⟨ok,_,eq⟩ => ⟨ok,eq⟩⟩
  | symbols a b =>
    rw [passes,decide_eq_true_eq]
    exact ⟨fun eq => ⟨eq,symbol_failure⟩,And.left⟩
  | hooks s a b c =>
    rw [passes,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun ⟨ok,eq⟩ => ⟨ok,eq,hook_failures s⟩,fun ⟨ok,eq,_⟩ => ⟨ok,eq⟩⟩

def approved (array : Bool) (p : Program) := decide (p.array = array) && passes p
def Observed (array : Bool) (p : Program) := p.array = array ∧ Runs p

theorem approved_iff : approved usesArray p = true ↔ Observed usesArray p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq,passes_iff];rfl

end JsProof.Test262.ErrorSequence

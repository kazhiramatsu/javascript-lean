import Test262GlobalLayerFlow
import Test262GlobalLayerNested
import Test262GlobalTopBase
import Test262EvalPreflightGate
import Test262LexicalDynamicState

/-!
Two direct evaluations and two new Scripts sharing a global. Sloppy direct eval creates configurable bindings. Strict direct eval uses fresh temporary declarative bindings. The nested Scripts can create lexical names in both cases.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalSelected
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
open TopLevel (find)
open GlobalLayer (V Reader piece literal caught closed same reserve pending installed initial)

inductive Kind where
  | variable | function
  deriving Repr, DecidableEq, Lean.ToExpr

def Kind.name : Kind → String
  | .variable => "test262Var"
  | .function => "test262Fn"

def Kind.header (k : Kind) : List Lexeme :=
  match k with
  | .variable => [.word "var",.word k.name,.semi]
  | .function => [.word "function",.word k.name,.lp,.rp,.lc,.rc]

def Kind.definitions (k : Kind) : List EvalPreflight.Name :=
  [⟨if k = .variable then .binding else .ordinary,k.name⟩]

def Kind.value : Kind → V
  | .variable => .undef
  | .function => .object 4

def read (source : Text) : Option Kind := do
  let ts ← WhiteLex.fromText source
  if let some [] := take Kind.variable.header ts then return .variable
  let [] ← take Kind.function.header ts | none
  return .function

def decode (s : Text) := (read s).map (EvalResult.Decoded.body false)

def evalEnv : Env := ⟨{},[]⟩

def fresh (e : Env) (k : Kind) := e.target.put (key k.name) (.fresh k.value)
def live (e : Env) (k : Kind) : Env := {e with target := fresh e k}

def globalDecl (e : Env) (k : Kind) : Option Env := do
  let x := key k.name
  if (e.target.own x).isNone then
    match k with
    | .variable =>
      return {e with target := ← LexicalDynamic.declare e.target x true}
    | .function =>
      let (i,h) := FunctionNew.ordinary (initial e.target) k.name 0
      let g ← Objects.Properties.define e.target x (.full (.fresh (.object i)))
      let (.normal true,t) ← set GlobalTop.absent (h.setNode 2 g) 2 x (.object i) (.object 2) 1
        | none
      return {e with target := ← t.node 2}
  else none

def temporary (e : Env) (k : Kind) : Option Env := do
  let x := key k.name
  let declared := pending e x true
  let initialized ← declared.initialize x k.value
  guard (initialized.read (.script true) x = some k.value)
  return e

def gate (direct strict : Bool) (k : Kind) (e : Env) :=
  EvalPreflight.preflight {} direct strict e.target k.definitions

def evaluate (direct strict : Bool) (k : Kind) (e : Env) :
    Option (EvalResult.Completion × Env) := do
  let target ← match gate direct strict k e with
    | .ready .global => globalDecl e k
    | .ready .privateEval => temporary e k
    | _ => none
  return (.empty,target)

def engine : EvalResult.Engine Kind Env := ⟨decode,evaluate⟩

def first (strict : Bool) := if strict then evalEnv else live evalEnv .variable
def prior (strict : Bool) := if strict then first strict else live (first strict) .function

def a := key Kind.variable.name
def b := key Kind.function.name

def afterLet (strict : Bool) (x : Nat) :=
  installed (pending (prior strict) a true) a true (number x)
def afterConst (strict : Bool) (x y : Nat) :=
  installed (pending (afterLet strict x) b false) b false (number y)

def Route (strict : Bool) (k : Kind) (e t : Env) :=
  gate true strict k e =
      .ready (if strict then .privateEval else .global) ∧
  (if strict then temporary e k else globalDecl e k) = some t ∧
  (if strict then e = t else t.target.own (key k.name) = some (.fresh k.value))

theorem routing (strict : Bool) :
    Route strict .variable evalEnv (first strict) ∧
    Route strict .function (first strict) (prior strict) ∧
    (FunctionNew.ordinary (initial (first strict).target) Kind.function.name 0).2.node 4 =
      some (FunctionNew.ordinaryFunction Kind.function.name 0 3) := by
  cases strict <;> exact ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl⟩

def Input (s : Text) := Objects.Value.primitive (.text s)
def Actual (strict : Bool) (s : Text) (e t : Env) :=
  EvalResult.Performs engine true ⟨strict,true⟩ (Input s) e (.normal .undef) t

theorem actual {s strict k e t} (decoded : read s = some k) (setup : Route strict k e t) :
    Actual strict s e t := by
  apply EvalResult.Performs.complete (directive := false) (body := k)
    (c := .empty) (text := s) rfl rfl
  · change decode s = _
    rw [decode,decoded];rfl
  · change evaluate true ((EvalResult.Site.mk strict true).strict false) k e = _
    cases strict
    · change evaluate true false k e = _
      rw [evaluate,setup.1]
      change (globalDecl e k).bind _ = _
      rw [show globalDecl e k = some t from setup.2.1]
      rfl
    · change evaluate true true k e = _
      rw [evaluate,setup.1]
      change (temporary e k).bind _ = _
      rw [show temporary e k = some t from setup.2.1]
      rfl

def Transfer (strict : Bool) (x y : Nat) :=
  let l := afterLet strict x
  let c := afterConst strict x y
  reserve false (prior strict) a true = some (pending (prior strict) a true) ∧
  (pending (prior strict) a true).initialize a (number x) = some l ∧
  l.read (.script strict) a = some (number x) ∧
  reserve false l b false = some (pending l b false) ∧
  (pending l b false).initialize b (number y) = some c ∧
  c.read (.script strict) b = some (number y) ∧
  c.read (.script strict) a = some (number x) ∧
  c.target = (prior strict).target ∧
  c.target.own a = (if strict then none else some (Descriptor.fresh .undef)) ∧
  c.target.own b = (if strict then none else some (Descriptor.fresh (.object 4)))

theorem transfer (strict : Bool) (x y : Nat) : Transfer strict x y := by
  cases strict <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.GlobalSelected

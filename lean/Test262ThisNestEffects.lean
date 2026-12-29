import Test262ThisNestChain

/-!
The guarded programs use strict equality and ToBoolean. A bare harness call demands true while paired sameValue calls inspect the actual operands. A failing first check suppresses the outer read in every form. A skipped throw and a successful assertion both complete with undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisNest
open GeneratorMeta (key ascii num str flag unpack repack)
open DescriptorScripts (Store V typeofValue)
open FunctionThis (initial)
open ThisForward (dispatch root Frame)

inductive Predicate where
  | typeIsUndefined
  | isGlobal
  deriving Lean.ToExpr, DecidableEq

def Predicate.applies (v : V) : Predicate → Bool
  | .typeIsUndefined => GeneratorMeta.strict (classified v) (str "undefined")
  | .isGlobal => GeneratorMeta.strict v root

def Predicate.operand (v : V) : Predicate → V
  | .typeIsUndefined => classified v
  | .isGlobal => v

def Predicate.desired : Predicate → V
  | .typeIsUndefined => str "undefined"
  | .isGlobal => root

def Predicate.mode : Predicate → Bool
  | .typeIsUndefined => true
  | .isGlobal => false

theorem tests (rhs : Predicate) (mode : Bool) :
    rhs.applies (bare mode) = decide (mode = rhs.mode) ∧
    Properties.same (rhs.operand (bare mode)) rhs.desired = decide (mode = rhs.mode) :=
  by cases rhs <;> cases mode <;> exact ⟨rfl,rfl⟩

inductive Finish where
  | assertions | combined | guarded
  deriving Lean.ToExpr, DecidableEq

inductive End where
  | normal | failedAssertion | threw
  deriving Lean.ToExpr, DecidableEq

structure Events where
  first : V
  second : Option V
  checked : List V
  completion : End

def compare (actual expected : V) :=
  if Properties.same actual expected then End.normal else .failedAssertion

def condition (b : Bool) :=
  if GeneratorMeta.truth (flag b) then End.normal else .threw

def checkOne (guarded : Bool) (v : V) : Events :=
  let x := classified v
  let y := str "undefined"
  if guarded then ⟨x,none,[],condition (GeneratorMeta.strict x y)⟩
  else ⟨x,none,[x],compare x y⟩

def combination (guarded : Bool) (inner outer : V) (rhs : Predicate) : Events :=
  let x := classified inner
  let left := GeneratorMeta.strict x (str "undefined")
  let pair : Bool × Option V :=
    if left then (rhs.applies outer,some (rhs.operand outer)) else (false,none)
  if guarded then ⟨x,pair.2,[],condition pair.1⟩
  else ⟨x,pair.2,[flag pair.1],compare (flag pair.1) (flag true)⟩

def comparisons (inner outer : V) (rhs : Predicate) : Events :=
  let x := classified inner
  if Properties.same x (str "undefined") then
    let right := rhs.operand outer
    ⟨x,some right,[x,right],compare right rhs.desired⟩
  else ⟨x,none,[x],.failedAssertion⟩

def observe (inner outer : V) (rhs : Predicate) : Finish → Events
  | .assertions => comparisons inner outer rhs
  | .combined => combination false inner outer rhs
  | .guarded => combination true inner outer rhs

theorem short_circuit (out : V) (p : Predicate) (f : Finish) :
    let events := observe (bare false) out p f
    events.second = none ∧ events.completion = (if f = .guarded then .threw else .failedAssertion) :=
  by cases f <;> exact ⟨rfl,rfl⟩

theorem continues (out : V) (p : Predicate) (f : Finish) :
    (observe (bare true) out p f).second = some (p.operand out) :=
  by cases f <;> rfl

theorem first (m guarded : Bool) :
    decide ((checkOne guarded (bare m)).completion = .normal) = m :=
  by cases m <;> cases guarded <;> rfl

theorem both (inner outer : Bool) (rhs : Predicate) (finish : Finish) :
    decide ((observe (bare inner) (bare outer) rhs finish).completion = .normal) =
      (inner && decide (outer = rhs.mode)) := by
  cases inner <;> cases outer <;> cases rhs <;> cases finish <;> rfl

def Finish.count : Finish → Nat
  | .guarded => 0
  | .combined => 1
  | .assertions => 2

theorem counts (p : Predicate) (f : Finish) :
    let e := observe (bare true) (bare p.mode) p f
    e.checked.length = f.count ∧ e.first = str "undefined" ∧ e.second = some p.desired :=
  by cases p <;> cases f <;> exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.ThisNest

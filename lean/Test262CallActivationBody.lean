import Test262CallActivationBindings
import Test262CompoundNumbers

/-!
Simple parameters, uninitialized var and hoisted ordinary declarations. Each invocation has an independent ordinary-function heap projection. Nested declarations are installed before the return expression, even when their source text occurs after it. Only their identity, typeof and inherited constructor are inspected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallActivation
open GeneratorMeta (V key ascii num str flag unpack repack)
open FunctionReturn (Frame Env fetch)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open ThisForward (Reader)

inductive Expr where
  | direct
  | tag (name : String)
  | removeFirst
  | missing (both : Bool)
  | cube
  | concat (left : Text)
  deriving Lean.ToExpr

structure Code where
  names : List String
  reserve : Bool
  returns : Expr
  inner : Option String
  deriving Lean.ToExpr

def Code.permitted (strict : Bool) (c : Code) :=
  if strict then
    decide c.names.Nodup && decide (c.inner ≠ some "arguments") &&
      match c.returns with | .removeFirst => false | _ => true
  else true

theorem strict_names (ok : Code.permitted true c = true) :
    c.names.Nodup ∧ c.inner ≠ some "arguments" ∧ c.returns ≠ .removeFirst := by
  unfold Code.permitted at ok
  obtain ⟨pair,del⟩ := (Bool.and_eq_true ..).mp ok
  obtain ⟨nodup,binding⟩ := (Bool.and_eq_true ..).mp pair
  exact ⟨of_decide_eq_true nodup,of_decide_eq_true binding,fun bad => by rw [bad] at del;cases del⟩

structure Activation where
  frame : Frame
  heap : FunctionNew.Store
  closure : Option Objects.ObjectId

def Code.locals (strict : Bool) (args : List V) (c : Code) :=
  let bound := openFrame strict c.names args
  if c.reserve then declareVar bound "x" else bound

def activate (strict : Bool) (c : Code) (args : List V) : Activation :=
  let f := c.locals strict args
  match c.inner with
  | none => ⟨f,FunctionNew.start,none⟩
  | some name =>
    let (id,heap) := FunctionNew.ordinary FunctionNew.start name 0
    ⟨f.assign name (.object id),heap,some id⟩

def get (h : FunctionNew.Store) (id : Objects.ObjectId) (name : String) : Option V := do
  let (.normal v,_) ← Objects.get FunctionNew.deny h id (key name) (.object id) 2 | none
  pure v

def inspect (a : Activation) (v : V) : Option V := do
  let .object id := v | none
  let .object ctor ← get a.heap id "constructor" | none
  get a.heap ctor "prototype"

theorem published (strict c args) (found : Code.inner c = some name) :
    let a := activate strict c args
    a.frame.get name = some (.object 5) ∧ a.closure = some 5 ∧
      Objects.Get FunctionNew.deny a.heap 5 (key "constructor") (.object 5) 2
        (.normal (.object 3),a.heap) ∧
      Objects.Get FunctionNew.deny a.heap 3 (key "prototype") (.object 3) 2
        (.normal (.object 1),a.heap) ∧ inspect a (.object 5) = some (.object 1) := by
  rw [activate,found]
  exact ⟨FunctionReturn.local_first _ _ _,rfl,Objects.get_iff.mpr rfl,Objects.get_iff.mpr rfl,rfl⟩

def typeof (a : Activation) : V → Option V
  | .primitive .undef => some (str "undefined")
  | .primitive (.number _) => some (str "number")
  | .object i => if a.closure = some i then some (str "function") else none
  | _ => none

theorem installed (strict c args) (found : Code.inner c = some name) :
    let a := activate strict c args
    (a.frame.get name).bind (typeof a) = some (str "function") := by
  have proof := published strict c args found
  dsimp only
  rw [proof.1]
  exact ite_eq_left proof.2.1

def arithmetic (a : Activation) : Expr → Option V
  | .direct => a.frame.get "x"
  | .tag name => (a.frame.get name).bind (typeof a)
  | .removeFirst => do
    let (false,f) ← remove a.frame "a" | none
    f.get "a"
  | .missing more => do
    let b ← a.frame.get "b"
    let first := GeneratorMeta.strict b .undef
    if first && more then pure (flag (GeneratorMeta.strict (← a.frame.get "c") .undef))
    else pure (flag first)
  | .cube => do
    let .primitive (.number n) ← a.frame.get "x" | none
    let squared ← Compound.ArithmeticNumber.product n n
    pure (.primitive (.number (← Compound.ArithmeticNumber.product squared n)))
  | .concat s => do
    let .primitive (.number n) ← a.frame.get "x" | none
    let result := s ++ (← NumberText.render n)
    guard (result.length ≤ 9007199254740991)
    pure (.primitive (.text result))

theorem after_delete {a : Activation} (sloppy : a.frame.strict = false)
    (found : fetch "a" a.frame.localNames = some v) :
    arithmetic a .removeFirst = some v := by
  obtain ⟨removed,read⟩ := permanent sloppy found
  rw [arithmetic,removed]
  exact read

end JsProof.Test262.CallActivation

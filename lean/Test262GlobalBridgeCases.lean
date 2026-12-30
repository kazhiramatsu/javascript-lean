import Test262GlobalBridgeSetup

/-!
All five own descriptors are installed before attempting declarations. Both accessor enumerability bits come from the source. Never infer either bit from an assertion message. Setting the first data property enumerable makes the first function definable and the whole expectation false.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalBridge
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
open TopLevel (find)
open GlobalLayer (room reserve pending installed)
open EvalPreflight (Kind Name Definable canVar canFunction)
open JsProof.Objects.Properties (Applied define_iff)
open GlobalLayer (initial)

def data (w e : Bool) := Descriptor.data (number 0) w e false
def getterPair (g : Nat) (e : Bool) := Descriptor.accessor (some g) (some (g+2)) e false
def prop1 (e : Bool) := blank.target.put (key "data1") (data true e)
def prop2 (e : Bool) := (prop1 e).put (key "data2") (data false true)
def prop3 (e : Bool) := (prop2 e).put (key "data3") (data false false)
def accessor1 (e a : Bool) := (prop3 e).put (key "accessor1") (getterPair 4 a)
def five (e a b : Bool) : Env :=
  ⟨(accessor1 e a).put (key "accessor2") (getterPair 8 b),[]⟩

def pair (h : Heap Unit) :=
  let (_,t) := FunctionNew.ordinary h "get" 0
  let (_,u) := FunctionNew.ordinary t "set" 0
  u

def Defined (e a b : Bool) :=
  let ctors := pair (pair (initial (prop3 e)))
  Applied blank.target (key "data1") (.full (data true e)) (prop1 e) ∧
  Applied (prop1 e) (key "data2") (.full (data false true)) (prop2 e) ∧
  Applied (prop2 e) (key "data3") (.full (data false false)) (prop3 e) ∧
  ctors.node 4 = some (FunctionNew.ordinaryFunction "get" 0 3) ∧
  ctors.node 6 = some (FunctionNew.ordinaryFunction "set" 0 5) ∧
  ctors.node 8 = some (FunctionNew.ordinaryFunction "get" 0 7) ∧
  ctors.node 10 = some (FunctionNew.ordinaryFunction "set" 0 9) ∧
  Applied (prop3 e) (key "accessor1") (.full (getterPair 4 a)) (accessor1 e a) ∧
  Applied (accessor1 e a) (key "accessor2") (.full (getterPair 8 b)) (five e a b).target ∧
  (five e a b).target.own (key "accessor1") = some (getterPair 4 a) ∧
  (five e a b).target.own (key "accessor2") = some (getterPair 8 b)

theorem defined (e a b : Bool) : Defined e a b :=
  ⟨define_iff.mp rfl,define_iff.mp rfl,define_iff.mp rfl,rfl,rfl,rfl,rfl,
    define_iff.mp rfl,define_iff.mp rfl,rfl,rfl⟩

inductive Program where
  | names | variables | globalVars | property
  | deny (isFunction : Bool)
  | descriptors (firstEnumerable firstAccessor secondAccessor : Bool)
  deriving Repr, Lean.ToExpr

def Program.env : Program → Env
  | .names => third false
  | .variables => prior
  | .globalVars => both
  | .property => shadowed
  | .deny _ => locked
  | .descriptors e a b => five e a b

def Program.earlier : Program → Bool
  | .deny _ => false
  | _ => true

def Program.formed (strict : Bool) : Program → Prop
  | .names => Prepared strict false
  | .variables => Prepared strict true ∧ Replacement
  | .globalVars => FunctionsFirst strict
  | .property => Shadow
  | .deny _ => GlobalTop.Initialized strict counter falseV ∧
      locked.target = {beforeLock with extensible := false}
  | .descriptors e a b => Defined e a b

theorem formed (strict : Bool) (p : Program) : p.formed strict := by
  cases p with
  | names => exact prepare strict false
  | variables => exact ⟨prepare strict true,replaced_var⟩
  | globalVars => exact functions_first strict
  | property => exact shadows
  | deny _ => exact ⟨(lock strict).1,(lock strict).2.1⟩
  | descriptors e a b => exact defined e a b

def conflicting (form : Form) (name : String) := Trial.mk form name .syntaxError
def lexicalNames := ["test262Let","test262Const","test262Class"]
def globalNames := ["test262Var","test262Fn"]
def fields := ["data1","data2","data3","accessor1","accessor2"]
def methodFailure (x : String) := Trial.mk .function x .typeError

def Program.trials : Program → List Trial
  | .names => lexicalNames.map (conflicting .lexical)
  | .variables => lexicalNames.map (conflicting .variable) ++ lexicalNames.map (conflicting .function)
  | .globalVars => globalNames.map (conflicting .lexical)
  | .property => [conflicting .lexical "test262NonConfigurable"]
  | .deny fn => [⟨if fn then .function else .variable,"test262",.typeError⟩]
  | .descriptors _ _ _ => fields.map methodFailure

theorem initialPost (strict : Bool) (p : Program) : After strict p.earlier p.env := by
  cases p with
  | deny _ => exact (lock strict).2.2
  | names | variables | globalVars | property | descriptors _ _ _ =>
    exact noX strict rfl rfl rfl

def approved (p : Program) := allRefused p.env p.earlier p.trials
def Observed (strict : Bool) (p : Program) :=
  approved p = true ∧ p.formed strict ∧
  Series strict p.earlier p.env p.trials p.env

theorem evaluated (strict : Bool) (ok : approved p = true) : Observed strict p :=
  ⟨ok,formed strict p,observations ok (initialPost strict p)⟩

theorem descriptor_boundary (e a b : Bool) :
    approved (.descriptors e a b) = !e := by cases e <;> rfl

end JsProof.Test262.GlobalBridge

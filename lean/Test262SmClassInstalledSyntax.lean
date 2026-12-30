import Test262SmClassPrototypeInspect

/-!
Class syntax with distinct static and instance slots. The two classes are parsed independently, including each effect, the two yield arguments, semicolon insertion and the restricted newline position.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassInstalled
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held)

open SmClassPrototype (same endCheck verify verify_iff deep deep_iff)

abbrev piece := SmSuperSpread.piece
abbrev scheme := SmSuperSpread.scheme
abbrev lex := SmSuperSpread.lex

inductive Slot where
  | ctor | method | getter | setter | staticMethod | staticGetter | staticSetter
  deriving Lean.ToExpr, DecidableEq

def members : List Slot := [.method,.getter,.setter,.staticMethod,.staticGetter,.staticSetter]
def order : List Slot := .ctor::members
def declarations : List Slot := [.method,.getter,.setter,.ctor,.staticMethod,.staticGetter,.staticSetter]

def Slot.cell : Slot → String
  | .ctor => "constructorCalled"
  | .method => "methodCalled"
  | .getter => "getterCalled"
  | .setter => "setterCalled"
  | .staticMethod => "staticMethodCalled"
  | .staticGetter => "staticGetterCalled"
  | .staticSetter => "staticSetterCalled"

def Slot.label : Slot → String
  | .ctor => "constructor"
  | .method => "__proto__"
  | .getter => "getter"
  | .setter => "setter"
  | .staticMethod => "staticMethod"
  | .staticGetter => "staticGetter"
  | .staticSetter => "staticSetter"

def Slot.desc : Slot → String
  | .ctor => "aConstDesc"
  | .method => "aMethDesc"
  | .getter => "aGetDesc"
  | .setter => "aSetDesc"
  | .staticMethod => "aStaticMethDesc"
  | .staticGetter => "aStaticGetDesc"
  | .staticSetter => "aStaticSetDesc"

def Slot.kind : Slot → ClassStatic.Kind
  | .getter | .staticGetter => .getter
  | .setter | .staticSetter => .setter
  | _ => .method

def Slot.part (s : Slot) := match s.kind with
  | .getter => "get"
  | .setter => "set"
  | _ => "value"

def Slot.shared : Slot → Bool
  | .staticMethod | .staticGetter | .staticSetter => true
  | _ => false

def Slot.challenge : Slot → Bool
  | .ctor | .method => false
  | _ => true

def Slot.offset : Slot → Nat
  | .ctor => 0
  | .method => 1
  | .getter => 2
  | .setter => 3
  | .staticMethod => 4
  | .staticGetter => 5
  | .staticSetter => 6

structure Code where
  flags : List Bool
  first : Text
  second : Text
  deriving Lean.ToExpr

structure Program where
  declaration : Code
  expression : Code
  expected : Text
  deriving Lean.ToExpr

def signature (s : Slot) : List Lexeme :=
  let a : List Lexeme := if s.shared then [.word "static"] else []
  let b : List Lexeme := match s.kind with | .getter => [.word "get"] | .setter => [.word "set"] | _ => []
  let c : List Lexeme := if s.kind = .setter then [.word "x"] else []
  a ++ b ++ [Lexeme.word s.label,.lp] ++ c ++ [Lexeme.rp,.lc,.word s.cell,.eq]

def bodies : List Slot → Tokens → Option (List Bool × Tokens)
  | [],t => some ([],t)
  | s::ss,t => do
    let (b,t) ← booleanToken (← take (signature s) t)
    let (bs,t) ← bodies ss (← take [.rc] (← finish t))
    pure (b::bs,t)

def yieldOne (t : Tokens) : Option (Text × Tokens) := do
  let (v,t) ← textToken (← tight (← take [.word "yield"] t))
  pure (v,← finish t)

def code (t : Tokens) : Option (Code × Tokens) := do
  let (flags,t) ← bodies order (← take [.lc] t)
  let t ← take [.star,.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.lc] t
  let (x,t) ← yieldOne t
  let (y,t) ← yieldOne t
  pure (⟨flags,x,y⟩,← take [.rc,.rc] t)

end JsProof.Test262.SmClassInstalled

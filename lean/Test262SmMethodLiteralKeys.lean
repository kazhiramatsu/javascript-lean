import Test262SmMethodLiteralInput

/-!
Three computed names use prefix increment and decimal concatenation. Symbol creation and interning use distinct records. The descriptor assertions inspect the resulting method including its missing prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmMethodLiteral
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

/-- Each static identity is allocated exactly once. The two keys remain
different even if their supplied descriptions are identical. -/
def unique (x : Text) := Symbols.reserve (.localId 0 (some x)) []
def registered (x y : Text) := Symbols.intern y (unique x).2

theorem distinctSymbols (x y : Text) :
    (unique x).1 ≠ (registered x y).1 ∧
    Symbols.keyFor (registered x y).2 (unique x).1 = none ∧
    Symbols.keyFor (registered x y).2 (registered x y).1 = some y := by
  refine ⟨?_,?_,(Symbols.key_recovers _ _ )⟩
  · exact Nat.ne_of_lt (Nat.lt_succ_self _)
  · have localId := Symbols.reserved (.localId 0 (some x)) []
    have current := Symbols.stable (.registered y) localId
    exact congrArg (fun z => z.bind Symbols.Cell.key) (Symbols.reread current)

def Increment (n : Nat) (name : String) :=
  Update.adjust SmSuperUpdate.sum .inc (num n) = some (num (n+1)) ∧
    NumberText.render (.ofNat (n+1)) = some (NumberText.digits (n+1)) ∧
    Generated.name (n+1) = key name

theorem first : Increment 0 "foo1" := ⟨by decide +kernel,by decide +kernel,rfl⟩
theorem second : Increment 1 "foo2" := ⟨by decide +kernel,by decide +kernel,rfl⟩
theorem third : Increment 2 "foo3" := ⟨by decide +kernel,by decide +kernel,rfl⟩

def nextMethod (i : Nat) (title : String) (t : Tokens) : Option (Command × Tokens) := do
  let (v,t) ← returns (← take [.comma,.lb,.str Generated.stem,.plus,.increment,.word "i",.rb] t)
  pure (.define (Generated.name i) (.callable .method title (.constant v)),t)

def computed (t : Tokens) : Option (Slice × Tokens) := do
  let (v0,t) ← returns (← take [.word "var",.word "i",.eq,.number 0,.semi,.word "var",
    .word "a",.eq,.lc,.word "foo0",.colon,.word "function"] t)
  let (m1,t) ← nextMethod 1 "foo1" t
  let (m2,t) ← nextMethod 2 "foo2" t
  let (m3,t) ← nextMethod 3 "foo3" t
  let (v4,t) ← returns (← take [.comma,.word "foo4"] t)
  let t ← finish (← take [.rc] t)
  let (q0,t) ← test "a" "foo0" (.invoke [] none) t
  let (q1,t) ← test "a" "foo1" (.invoke [] none) t
  let (q2,t) ← test "a" "foo2" (.invoke [] none) t
  let (q3,t) ← test "a" "foo3" (.invoke [] none) t
  let (q4,t) ← test "a" "foo4" (.invoke [] none) t
  pure ([define "foo0" (.constant v0) .ordinary,m1,m2,m3,define "foo4" (.constant v4),
    q0,q1,q2,q3,q4],t)

def uniqueKey := Key.symbol (unique (ascii "1")).1
def registeredKey := Key.symbol (registered (ascii "1") (ascii "2")).1

def symbols (t : Tokens) : Option (Slice × Tokens) := do
  let t ← take [.word "var",.word "unique_sym",.eq,.word "Symbol",.lp,.str (ascii "1"),.rp,
    .comma,.word "registered_sym",.eq,.word "Symbol",.dot,.word "for",.lp,.str (ascii "2"),
    .rp,.semi] t
  let (x,t) ← returns (← take [.word "a",.eq,.lc,.lb,.word "unique_sym",.rb] t)
  let (y,t) ← returns (← take [.comma,.lb,.word "registered_sym",.rb] t)
  let t ← finish (← take [.rc] t)
  let (q1,t) ← expectation .here uniqueKey (.invoke [] none)
    (← take [.word "a",.lb,.word "unique_sym",.rb,.lp,.rp] (← same t))
  let (q2,t) ← expectation .here registeredKey (.invoke [] none)
    (← take [.word "a",.lb,.word "registered_sym",.rb,.lp,.rp] (← same t))
  pure ([.define uniqueKey (.callable .method "[1]" (.constant x)),
    .define registeredKey (.callable .method "[2]" (.constant y)),q1,q2],t)

def desc (name : String) (t : Tokens) := do
  expectation .other (key name) .read (← take [.word "b",.dot,.word name] (← same t))

def metadata (t : Tokens) : Option (Slice × Tokens) := do
  let (x,t) ← returns (← take [.word "a",.eq,.lc,.word "b"] t)
  let t ← take [.rc,.semi,.word "b",.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",
    .lp,.word "a",.comma,.str (ascii "b"),.rp,.semi] t
  let (q0,t) ← desc "configurable" t
  let (q1,t) ← desc "enumerable" t
  let (q2,t) ← desc "writable" t
  let (q3,t) ← expectation .other (key "value") (.invoke [] none)
    (← take [.word "b",.dot,.word "value",.lp,.rp] (← same t))
  let (q4,t) ← expectation (.target (key "b")) (key "prototype") .read
    (← take [.word "a",.dot,.word "b",.dot,.word "prototype"] (← same t))
  let (q5,t) ← expectation (.target (key "b")) (key "prototype") .own
    (← take [.word "a",.dot,.word "b",.dot,.word "hasOwnProperty",.lp,
      .str (ascii "prototype"),.rp] (← same t))
  pure ([define "b" (.constant x),.descriptor (key "b"),q0,q1,q2,q3,q4,q5],t)

end JsProof.Test262.SmMethodLiteral

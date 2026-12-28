import Test262EvalPreflightGate

/-!
A complete eval body here contains one to three declarations, optionally preceded by a literal directive. The nested grammar permits end-of-input ASI only on a final var declaration. The outer shells record lexical records and all Script-level var names, including unentered conditional arms.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalPreflight
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open EvalResult (Site Engine)
open FunctionNew.Read (Reader)
open EvalScopes (Call)

structure Body where
  directive : Bool
  declarations : List Name
  deriving DecidableEq, Lean.ToExpr

def known (x : String) :=
  ["x","NaN","shouldNotBeDefined","shouldNotBeDefined1","shouldNotBeDefined2",
    "unlikelyVariableName"].contains x

def header : Reader Name
  | ⟨.word "var",_⟩ :: ⟨.word x,_⟩ :: t => do
    guard (known x)
    let rest ← if t.isEmpty then pure [] else take [.semi] t
    pure (⟨.binding,x⟩,rest)
  | ⟨.word "function",_⟩ :: ts => do
    let (kind,ts) := match ts with
      | ⟨.star,_⟩ :: t => (Kind.generator,t)
      | t => (Kind.ordinary,t)
    let ⟨.word x,_⟩ :: t := ts | none
    guard (known x)
    pure (⟨kind,x⟩,← take [.lp,.rp,.lc,.rc] t)
  | _ => none

def declarations : Nat → Tokens → Option (List Name)
  | 0, _ => none
  | n+1, ts => do
    let (d,tail) ← header ts
    if tail.isEmpty then pure [d] else pure (d :: (← declarations n tail))

def readBody (text : Text) : Option Body := do
  let ts ← AnnexConflict.rescan text
  let directive := EvalStrictness.directive text
  let tail ← LexicalDynamic.skipDirective directive ts
  let ds ← declarations 3 tail
  pure ⟨directive,ds⟩

def Recovered (text : Text) (b : Body) :=
  ∃ ts tail, AnnexConflict.Recovered text ts ∧ b.directive = EvalStrictness.directive text ∧
    LexicalDynamic.skipDirective b.directive ts = some tail ∧
    declarations 3 tail = some b.declarations

theorem recovered {text b} (ok : readBody text = some b) : Recovered text b := by
  obtain ⟨ts,lexed,ok⟩ := unpack ok
  obtain ⟨tail,skipped,ok⟩ := unpack ok
  obtain ⟨ds,parsed,ok⟩ := unpack ok
  cases ok
  exact ⟨ts,tail,AnnexConflict.rescan_sound lexed,rfl,skipped,parsed⟩

def decode (text : Text) : Option (EvalResult.Decoded Body) := do
  let b ← readBody text
  pure (.body b.directive b)

theorem decoded {text b} (ok : readBody text = some b) :
    decode text = some (.body b.directive b) := repack ok rfl

inductive Shell where
  | untouched (kind : Kind)
  | catchType (restricted : Bool)
  | helperType (restricted : Bool)
  | letX (block : Bool)
  | localThrow | globalCatch
  deriving DecidableEq, Lean.ToExpr

def Shell.place : Shell → Scope
  | .letX false | .globalCatch => {globalNames := ["x"]}
  | .letX true => {crossed := [[],["x"]]}
  | .localThrow => {crossed := [[],["x"]], inFunction := true}
  | .helperType _ => {inFunction := true}
  | _ => {}

def Shell.sealed : Shell → Bool
  | .catchType sealed | .helperType sealed => sealed
  | _ => false

def Shell.slots : Shell → List String
  | .catchType false => ["error"]
  | .catchType true => ["nonExtensible","error"]
  | .helperType true => ["nonExtensible"]
  | .globalCatch => ["caught"]
  | _ => []

def Shell.typed : Shell → Call → Body → Bool
  | .untouched kind,c,b =>
    let ds : List Name := if c.direct then [⟨kind,"shouldNotBeDefined"⟩,⟨.ordinary,"NaN"⟩]
      else [⟨kind,"shouldNotBeDefined1"⟩,⟨.ordinary,"NaN"⟩,⟨kind,"shouldNotBeDefined2"⟩]
    decide (b = ⟨false,ds⟩)
  | .catchType sealed,_,b | .helperType sealed,_,b =>
    if sealed then decide (b = ⟨false,[⟨.binding,"unlikelyVariableName"⟩]⟩)
    else decide (b = ⟨false,[⟨.ordinary,"NaN"⟩]⟩) ||
      decide (b = ⟨false,[⟨.generator,"NaN"⟩]⟩)
  | .letX _,_,b => decide (b.declarations = [⟨.binding,"x"⟩])
  | .localThrow,_,b | .globalCatch,_,b => decide (b = ⟨false,[⟨.binding,"x"⟩]⟩)

structure Scenario where
  shell : Shell
  call : Call
  body : Body
  deriving Lean.ToExpr

structure Program where
  mode : Mode
  test : Scenario
  deriving Lean.ToExpr

end JsProof.Test262.EvalPreflight

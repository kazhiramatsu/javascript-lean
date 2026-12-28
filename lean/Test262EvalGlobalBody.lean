import Test262EvalGlobalAccess

/-!
Nested eval scripts. The read of x or f occurs textually before its declaration. A duplicate function pair retains both bodies. Each return checks the restricted line break using the common AnnexEval.functionBody reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalGlobal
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
open AnnexEval (State Literal)
open AnnexOverwrite (globalId)
open AnnexProperty (view self allowed permit)
open Objects.Properties (Fields Applied)
open AsyncFromSync (booleanToken endObject)

inductive Code where
  | binding (newValue : Option Nat)
  | function (n : Nat)
  | duplicate (first last : Text)
  deriving Lean.ToExpr, DecidableEq

def Code.name : Code → String
  | .binding _ => "x"
  | _ => "f"

def Code.declarations : Code → List EvalPreflight.Name
  | .binding _ => [⟨.binding,"x"⟩]
  | .function _ => [⟨.ordinary,"f"⟩]
  | .duplicate .. => [⟨.ordinary,"f"⟩,⟨.ordinary,"f"⟩]

def Code.selected : Code → Option Literal
  | .binding _ => none
  | .function n => some (.number n)
  | .duplicate _ last => some (.text last)

def Code.helper : Code → Bool
  | .duplicate .. => false
  | _ => true

def literal : Reader (Option Nat)
  | ⟨.word "undefined",_⟩ :: ts => some (none,ts)
  | ⟨.number n,_⟩ :: ts => some (some n,ts)
  | _ => none

def parseInner : Tokens → Option Code
  | ⟨.word "x",_⟩ :: t => do
    let ts ← take [.semi,.word "var",.word "x"] t
    match ts with
    | [⟨.semi,_⟩] => pure (.binding none)
    | _ => do
      let (n,t) ← numberToken (← take [.eq] ts)
      let [] ← take [.semi] t | none
      pure (.binding (some n))
  | ⟨.word "f",_⟩ :: t => do
    let (v,t) ← AnnexEval.functionBody (← take [.semi] t)
    match v,t with
    | .number n,[] => pure (.function n)
    | .text a,t => do
      let (.text b,[]) ← AnnexEval.functionBody t | none
      pure (.duplicate a b)
    | _,_ => none
  | _ => none

def inner (text : Text) : Option Code := do
  let ts ← AnnexConflict.rescan text
  parseInner (← take [.word "initial",.eq] ts)

def Recovered (text : Text) (c : Code) :=
  ∃ ts t, AnnexConflict.Recovered text ts ∧
    take [.word "initial",.eq] ts = some t ∧ parseInner t = some c

theorem recovered {text c} (ok : inner text = some c) : Recovered text c := by
  obtain ⟨ts,scanned,ok⟩ := unpack ok
  obtain ⟨t,assignment,read⟩ := unpack ok
  exact ⟨ts,t,AnnexConflict.rescan_sound scanned,assignment,read⟩

def decode (text : Text) : Option (EvalResult.Decoded Code) := do
  let c ← inner text
  pure (.body false c)

structure Attributes where
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving DecidableEq, Lean.ToExpr

def Attributes.fields (a : Attributes) : Fields :=
  {writable := some a.writable, enumerable := some a.enumerable,
    configurable := some a.configurable}

inductive Prior where
  | absent
  | binding (n : Nat)
  | property (attributes : Attributes)
  deriving Lean.ToExpr

inductive Claim where
  | binding (verified initial : Option Nat) (attributes : Attributes)
  | single (n : Nat) (attributes : Attributes)
  | duplicate (saved current : Text)
  deriving Lean.ToExpr

structure Scenario where
  nul : Bool
  prior : Prior
  call : Call
  code : Code
  claim : Claim
  deriving Lean.ToExpr

structure Program where
  mode : Mode
  test : Scenario
  deriving Lean.ToExpr

def lex := AsyncFromSync.lexAll

end JsProof.Test262.EvalGlobal

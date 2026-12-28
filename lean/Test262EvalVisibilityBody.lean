import Test262EvalCellsDispatch
import Test262EvalGlobalParse

/-!
Each parsed eval argument is a whole Script with one declaration. The raw directive is verified before taking its decoded token. Binding names are disjoint from the harness and scaffold names.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalVisibility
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
open AnnexEval (Literal)
open AnnexOverwrite (globalId)
open AnnexProperty (view self allowed permit)
open Objects.Properties (Fields Applied)
open AsyncFromSync (booleanToken endObject)
open Objects.Compound
open EvalPreflight (Destination)
open EvalCells (Store Heap Scope inside top nested enter localId localFrame outer evalId root
  FunctionBody readValue absent context gate destination owner instantiate writeVar)

inductive Code where
  | fn (body : FunctionBody)
  | binding (n : Nat)
  deriving Lean.ToExpr, DecidableEq

def Code.function : Code → Option FunctionBody
  | .fn body => some body
  | .binding _ => none

structure Body where
  directive : Bool
  name : String
  code : Code
  deriving Lean.ToExpr, DecidableEq

def subject (x : String) :=
  ["fun","_10_4_2_1_2_fun","_10_4_2_1_4_fun","x","foo","_10_4_2_3_c_1_s",
    "_10_4_2_3_c_2_s","_10_4_2_3_c_3_s"].contains x

def statement : Tokens → Option (String × Code)
  | ⟨.word "var",_⟩ :: ⟨.word x,_⟩ :: t => do
    let (n,t) ← numberToken (← take [.eq] t)
    let [] ← AsyncFromSync.finish t | none
    pure (x,.binding n)
  | ⟨.word "function",_⟩ :: ⟨.word x,_⟩ :: t => do
    match take [.lp,.rp,.lc,.rc] t with
    | some [] => pure (x,.fn .empty)
    | _ => do
      let t ← take [.lp,.word "x",.rp,.lc] t
      let t ← AsyncFromSync.start "return" t
      let [] ← take [.rc] (← AsyncFromSync.finish (← take [.word "x"] t)) | none
      pure (x,.fn .identity)
  | _ => none

def inner (text : Text) : Option Body := do
  let ts ← AnnexConflict.rescan text
  let d := EvalStrictness.directive text
  let t ← LexicalDynamic.skipDirective d ts
  let (name,code) ← statement t
  guard (subject name)
  pure ⟨d,name,code⟩

def Recovered (text : Text) (b : Body) :=
  ∃ ts tail, AnnexConflict.Recovered text ts ∧ EvalStrictness.directive text = b.directive ∧
    LexicalDynamic.skipDirective b.directive ts = some tail ∧
    statement tail = some (b.name,b.code) ∧ subject b.name = true

theorem recovered {text b} (ok : inner text = some b) : Recovered text b := by
  obtain ⟨ts,lexed,ok⟩ := unpack ok
  obtain ⟨t,skipped,ok⟩ := unpack ok
  obtain ⟨⟨x,c⟩,parsed,ok⟩ := unpack ok
  obtain ⟨_,accepted,ok⟩ := unpack ok
  cases ok
  exact ⟨ts,t,AnnexConflict.rescan_sound lexed,rfl,skipped,parsed,allowed accepted⟩

def decode (text : Text) : Option (EvalResult.Decoded Body) := do
  let b ← inner text
  pure (.body b.directive b)

inductive Test where
  | compareTypes (localType globalType : Text)
  | privateFn (expected : Text)
  | nestedVar (before expected : Nat) (msg : Bool)
  | globalVar (before expected : Nat)
  | strictWrite (rhs : Nat)
  | distinct (before localExpected globalExpected : Nat)
  | noLeak
  deriving Lean.ToExpr

def Test.scope : Test → Scope
  | .nestedVar .. => nested
  | .noLeak | .strictWrite _ => top
  | _ => inside

def Test.localCall : Test → Bool
  | .noLeak | .strictWrite _ => false
  | _ => true

structure Scenario where
  test : Test
  call : Call
  body : Body
  deriving Lean.ToExpr

structure Program where
  mode : Mode
  test : Scenario
  deriving Lean.ToExpr

def lex := AsyncFromSync.lexAll

end JsProof.Test262.EvalVisibility

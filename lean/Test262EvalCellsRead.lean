import Test262EvalCellsDispatch
import Test262EvalGlobalParse

/-!
Complete noStrict direct eval setup, optional local var, function body, mutations, escaping callback and later observations. The variable and function cases must agree on the spelling checked by the final attempted read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalCells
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

inductive Change where
  | untouched | overwrite (n : Nat) | deletion
  deriving DecidableEq, Lean.ToExpr

inductive Decl where
  | variableX | functionF (n : Nat)
  deriving DecidableEq, Lean.ToExpr

def Decl.name : Decl → String
  | .variableX => "x"
  | .functionF _ => "f"

def Decl.body : Decl → Option FunctionBody
  | .variableX => none
  | .functionF n => some (.constant n)

structure Body where
  decl : Decl
  change : Change
  deriving DecidableEq, Lean.ToExpr

def Body.name (b : Body) := b.decl.name

def modification (name : String) : Reader Change
  | ⟨.word "delete",_⟩ :: ts => do
    let t ← take [.word name,.semi,.word "postDeletion",.eq,.word "function",.lp,
      .rp,.lc,.word name,.semi,.rc,.semi] ts
    pure (.deletion,t)
  | ts => do
    match take [.word name,.eq] ts with
    | none => pure (.untouched,ts)
    | some t => do
      let (n,t) ← numberToken t
      pure (.overwrite n,← take [.semi,.word "postAssignment",.eq,.word name,.semi] t)

def inner (text : Text) : Option Body := do
  let ts ← AnnexConflict.rescan text
  let ⟨.word x,_⟩ :: ⟨.semi,_⟩ :: t ← take [.word "initial",.eq] ts | none
  let (change,t) ← modification x t
  if x = "x" then do
    let [] ← take [.word "var",.word "x",.semi] t | none
    pure ⟨.variableX,change⟩
  else do
    guard (x = "f")
    let (.number n,[]) ← AnnexEval.functionBody t | none
    pure ⟨.functionF n,change⟩

def decode (text : Text) : Option (EvalResult.Decoded Body) := do
  let b ← inner text
  pure (.body false b)

theorem recovered {text b} (ok : inner text = some b) :
    ∃ ts, AnnexConflict.Recovered text ts ∧ inner text = some b := by
  have done := ok
  obtain ⟨ts,a,_⟩ := unpack ok
  exact ⟨ts,AnnexConflict.rescan_sound a,done⟩

structure Program where
  source : Text
  body : Body
  prior : Option Nat
  initiallyNull : Bool
  expected : Option Nat
  changed : Option Nat
  deriving Lean.ToExpr

def lex := AsyncFromSync.lexAll

namespace Read

def opening (post : String) : Reader Bool
  | ⟨.comma,_⟩ :: ts => do pure (false,← take [.word post,.semi] ts)
  | ts => do pure (true,← take [.eq,.word "null",.semi,.word "var",.word post,.semi] ts)

inductive Slot where
  | none | assignment | deletion
  deriving DecidableEq

def setupPost (name : String) (slot : Slot) : Reader (Bool × Slot) := fun ts => do
  let (b,t) ← opening name ts
  pure ((b,slot),t)

def setup : Reader (Bool × Slot)
  | ⟨.semi,_⟩ :: ts => some ((false,.none),ts)
  | ts => setupPost "postDeletion" .deletion ts <|> setupPost "postAssignment" .assignment ts

def prior : Reader (Option (String × Nat))
  | ⟨.word "var",_⟩ :: ⟨.word name,_⟩ :: t => do
    let (n,t) ← numberToken (← take [.eq] t)
    pure (some (name,n),← take [.semi] t)
  | ts => some (none,ts)

def admitted : Slot → Change → Bool
  | .none,.untouched | .assignment,.overwrite _ | .deletion,.deletion => true
  | _,_ => false

def answer : Decl → Reader (Option Nat)
  | .variableX => fun ts => do
    let (v,t) ← EvalGlobal.literal (← EvalGlobal.Read.checked [.word "initial"] ts)
    pure (v,← take [.rp,.semi] t)
  | .functionF _ => fun ts => do
    let t ← take [.str (ascii "function"),.rp,.semi]
      (← EvalGlobal.Read.checked [.word "typeof",.word "initial"] ts)
    let (n,t) ← numberToken (← EvalGlobal.Read.checked [.word "initial",.lp,.rp] t)
    pure (some n,← take [.rp,.semi] t)

def checkChange : Change → Reader (Option Nat)
  | .overwrite _ => fun ts => do
    let (v,t) ← numberToken (← EvalGlobal.Read.checked [.word "postAssignment"] ts)
    pure (some v,← take [.comma,.str (ascii "binding is mutable"),.rp,.semi] t)
  | _ => fun t => some (none,t)

def invocation (b : Body) (t : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma] t
  match b.change with
  | .deletion =>
    let rest : List Lexeme := match b.decl with
      | .functionF _ => [.comma,.str (ascii "binding may be deleted")]
      | _ => []
    take ([.word "postDeletion"] ++ rest ++ [.rp,.semi]) t
  | _ =>
    take [.word "function",.lp,.rp,.lc,.word b.name,.semi,.rc,.rp,.semi] t

def script : Reader Program := fun ts => do
  let ((nul,slot),t) ← setup (← take [.word "var",.word "initial"] ts)
  let (old,t) ← prior (← take [.lp,.word "function",.lp,.rp,.lc] t)
  let (src,t) ← textToken (← take [.word "eval",.lp] t)
  let b ← inner src
  guard (admitted slot b.change)
  guard (old.isSome == decide (slot = .none))
  guard (old.all (fun p => p.1 == b.name))
  let t ← take [.rp,.semi,.rc,.lp,.rp,.rp,.semi] t
  let (v,t) ← answer b.decl t
  let (changed,t) ← checkChange b.change t
  pure (⟨src,b,old.map Prod.snd,nul,v,changed⟩,← invocation b t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,tail⟩,source,ok⟩ := unpack ok
    cases tail with
    | nil => cases ok; exact source
    | cons => cases ok
  · exact fun ok => repack ok rfl

theorem argument {ts p} (ok : parse ts = some p) : inner p.source = some p.body := by
  have parsed := parse_iff.mp ok
  obtain ⟨_,_,parsed⟩ := unpack parsed
  obtain ⟨⟨⟨_,_⟩,_⟩,_,parsed⟩ := unpack parsed
  obtain ⟨_,_,parsed⟩ := unpack parsed
  obtain ⟨⟨_,_⟩,_,parsed⟩ := unpack parsed
  obtain ⟨_,_,parsed⟩ := unpack parsed
  obtain ⟨⟨_,_⟩,_,parsed⟩ := unpack parsed
  obtain ⟨_,arg,parsed⟩ := unpack parsed
  obtain ⟨_,_,parsed⟩ := unpack parsed
  obtain ⟨_,_,parsed⟩ := unpack parsed
  obtain ⟨_,_,parsed⟩ := unpack parsed
  obtain ⟨_,_,parsed⟩ := unpack parsed
  obtain ⟨⟨_,_⟩,_,parsed⟩ := unpack parsed
  obtain ⟨⟨_,_⟩,_,parsed⟩ := unpack parsed
  obtain ⟨_,_,parsed⟩ := unpack parsed
  rw [← (Prod.mk.inj (Option.some.inj parsed)).1]
  exact arg

end JsProof.Test262.EvalCells

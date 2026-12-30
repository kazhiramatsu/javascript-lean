import Test262DirectiveRead
import Test262EvalResultTransfer
import Test262LexicalDynamicState

/-!
A direct eval reads its full, decoded source before checking strict
reserved words. Rejected and unsupported programs remain distinct.
The ordinary global has fresh names and no inherited setters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DirectiveEval
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take different)
open Directive (Body effective localMode key number leading active_iff textMessage)
open EvalResult (Site Decoded Engine Performs perform perform_iff)
open Negative

def pubKey := key "public"
def extraKey := key "anotherVariableNotReserveWord"
def lastKey := key "anotherVariable"
def word (v : String) : Text := (bytes v).map Char.toNat

structure Inner where
  code : Body
  n : Nat
  second : Option Nat
  deriving Repr, Lean.ToExpr

/-- The two forms are deliberately separate. An assignment in a fresh
Function body reaches the global object. A declaration in that same direct
eval could instead be function-local. -/
def inner (assign : Bool) (ts : Tokens) : Option Inner := do
  let (head,t) ← leading ts
  if assign then
    let (n,[]) ← Directive.assignment "public" t | none
    return ⟨head ++ [.other],n,none⟩
  let (n,t) ← Directive.variableStatement "public" t
  let (middle,t) ← leading t
  if t.isEmpty then return ⟨head ++ (.other :: middle),n,none⟩
  let (m,t) ← Directive.variableStatement "anotherVariableNotReserveWord" t
  let (late,[]) ← leading t | none
  return ⟨head ++ (.other :: middle) ++ (.other :: late),n,some m⟩

def readInner (assign : Bool) (src : Text) : Option Inner := do
  inner assign (← WhiteLex.fromText src)

def Parsed (assign : Bool) (src : Text) (i : Inner) :=
  ∃ ts, WhiteLex.Scanned false (src.flatMap LiteralSpace.utf8) ts ∧ inner assign ts = some i

theorem recovered (parsed : readInner assign src = some i) : Parsed assign src i := by
  obtain ⟨ts,read,tokens⟩ := Assign.bind_some_iff.mp parsed
  exact ⟨ts,(WhiteLex.nested read).2,tokens⟩

def decode (caller assign : Bool) (src : Text) : Option (Decoded Inner) := do
  let i ← readInner assign src
  if effective caller i.code then return .syntaxError
  return .body (localMode i.code) i

/-- Variable statements supply empty completions. The last string
expression survives subsequent empty statements. -/
def statementList (c : EvalResult.Completion) : Body → EvalResult.Completion
  | [] => c
  | .literal value _::tail => statementList (.normal (.primitive (.text value))) tail
  | .other::tail => statementList c tail

def declareAll (g : Object) (other : Option Nat) : Option Object := do
  let g ← LexicalDynamic.declare g pubKey true
  if other.isSome then LexicalDynamic.declare g extraKey true else pure g

def execute (assign direct strict : Bool) (i : Inner) (g : Object) :
    Option (EvalResult.Completion × Object) := do
  guard (direct && !strict)
  if assign then
    let t ← LexicalDynamic.put g pubKey (number i.n)
    return (.normal (number i.n),t)
  let d ← declareAll g i.second
  let t ← LexicalDynamic.put d pubKey (number i.n)
  let out ← match i.second with
    | none => some t
    | some n => LexicalDynamic.put t extraKey (number n)
  return (statementList .empty i.code,out)

def engine (caller assign : Bool) : Engine Inner Object :=
  ⟨decode caller assign,execute assign⟩

def invoke (caller assign : Bool) (src : Text) (g : Object) :=
  perform (engine caller assign) true ⟨caller,true⟩ (.primitive (.text src)) g

def role (assign : Bool) := Directive.role "public" (if assign then .write else .binding)

theorem public_iff : Names.Permitted strict (role assign) ↔ strict = false := by
  cases strict with
  | false => exact ⟨fun _ => rfl,fun _ => (Directive.public_name _).1⟩
  | true =>
    constructor
    · intro good;exact ((Directive.public_name _).2 good).elim
    · intro h;cases h

theorem unsupported (miss : readInner assign src = none) (caller : Bool) (g : Object) :
    invoke caller assign src g = none := by
  have no : (engine caller assign).parse src = none := by
    change decode caller assign src = none
    rw [decode,miss];rfl
  rw [invoke,perform]
  change ((engine caller assign).parse src).bind _ = _
  rw [no];rfl

theorem blocked (src : Text) (caller assign : Bool) (g : Object) :
    perform (engine caller assign) false ⟨caller,true⟩ (.primitive (.text src)) g = none :=
  EvalResult.disabled _ _ _ rfl

theorem rejected {caller : Bool} (parsed : readInner assign src = some i)
    (strict : effective caller i.code = true) (g : Object) :
    ¬ Names.Permitted (effective caller i.code) (role assign) ∧
    invoke caller assign src g = some (.syntaxError,g) := by
  refine ⟨?_,EvalResult.parsesInvalid _ _ ?_⟩
  · rw [public_iff,strict]
    intro wrong;cases wrong
  · change decode caller assign src = some .syntaxError
    rw [decode,parsed]
    change (if effective caller i.code then _ else _) = _
    rw [strict];rfl

end JsProof.Test262.DirectiveEval

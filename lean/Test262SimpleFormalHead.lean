import Test262AsyncFromSyncSyntax
import Test262FunctionNewRealm
import Test262RuntimeDynamic
import ObjectArgumentsSelection
import ObjectCountedLoop

/-!
Simple function-expression names and parameters. The name grammar is finite and excludes all unconditionally reserved words. Strict mode restricts names even in a body that is never entered.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SimpleFormal
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open GeneratorMeta (ascii key str num V)
open AsyncFromSync (take finish tight textToken numberToken)
open JsProof.Objects

open FunctionNew (ordinary ordinaryFunction ordinaryPrototype deny)
open TopLevel (Env)

/-- Simple formals only. The trailing comma is a token-level separator
and does not create another binding or increase ExpectedArgumentCount. -/
structure Head where
  label : Option String
  params : List String
  deriving Repr, Lean.ToExpr

abbrev lex := AsyncFromSync.lexAll
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def allowedWord (x : String) :=
  ["arguments","eval","foo","a","f1","b"].contains x

def name : Reader String
  | ⟨.word x,_⟩ :: ts => if allowedWord x then some (x,ts) else none
  | _ => none

def formals : Nat → Reader (List String)
  | 0 => fun _ => none
  | k+1 => fun ts => do
    if let some ts := take [.rp] ts then
      return ([],ts)
    let (x,ts) ← name ts
    if let some ts := take [.rp] ts then
      return ([x],ts)
    let (tail,ts) ← formals k (← take [.comma] ts)
    pure (x::tail,ts)

def head : Reader Head := fun ts => do
  let ts ← take [.word "function"] ts
  let (label,ts) := match name ts with
    | some (x,ts) => (some x,ts)
    | none => (none,ts)
  let (ps,ts) ← formals 10 (← take [.lp] ts)
  pure (⟨label,ps⟩,ts)

def restricted : List String → Bool
  | [] => false
  | p::ps => Runtime.Dynamic.strictReserved p || restricted ps

def Head.allowed (h : Head) (strict : Bool) :=
  !strict || (!Runtime.Dynamic.strictReserved (h.label.getD "") &&
    !restricted h.params && !Arguments.Selection.duplicate h.params)

def Head.Legal (h : Head) (strict : Bool) :=
  strict = true → Runtime.Dynamic.strictReserved (h.label.getD "") = false ∧
    (∀ x ∈ h.params, Runtime.Dynamic.strictReserved x = false) ∧ h.params.Nodup

theorem unmarked {ps} : restricted ps = false ↔
    ∀ x ∈ ps, Runtime.Dynamic.strictReserved x = false := by
  induction ps with
  | nil => exact ⟨fun _ _ x => (nomatch x),fun _ => rfl⟩
  | cons a ps ih =>
    rw [restricted,Bool.or_eq_false_iff,ih]
    constructor
    · rintro ⟨h,t⟩ x hx
      cases hx with
      | head => exact h
      | tail _ rest => exact t _ rest
    · exact fun h => ⟨h _ (.head _),fun x hx => h x (.tail _ hx)⟩

theorem Head.allowed_iff {h : Head} {strict} :
    h.allowed strict = true ↔ h.Legal strict := by
  cases strict with
  | false => exact ⟨fun _ p => (nomatch p),fun _ => rfl⟩
  | true =>
    change ((!Runtime.Dynamic.strictReserved (h.label.getD "") &&
      !restricted h.params && !Arguments.Selection.duplicate h.params) = true) ↔ _
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true',Bool.not_eq_true',
      unmarked,Arguments.Selection.unique]
    exact ⟨fun ⟨⟨l,p⟩,n⟩ _ => ⟨l,p,n⟩,fun f => ⟨⟨(f rfl).1,(f rfl).2.1⟩,(f rfl).2.2⟩⟩

theorem duplicate_forbidden (h : Head) (dup : ¬ h.params.Nodup) :
    h.allowed true = false :=
  Bool.eq_false_iff.mpr (fun ok => dup ((Head.allowed_iff.mp ok) rfl).2.2)

theorem restricted_forbidden {h : Head} {x : String} (name : x ∈ h.params)
    (blocked : Runtime.Dynamic.strictReserved x = true) : h.allowed true = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have off := ((Head.allowed_iff.mp ok) rfl).2.1 x name
  rw [blocked] at off
  cases off

end JsProof.Test262.SimpleFormal

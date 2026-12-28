import ObjectDynamicFormals
import Test262DynamicFunctionTerms

/-! The generated source uses simple parameters and a small complete
function body. Check the raw decoded body for an exact directive before
parsing its remaining statement. Escaped lookalikes are excluded. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicFormals
open Objects.DynamicFunction (Source)
open BoundInvocation (Input)
open Values (Text)
open Assignments (ascii)

def eligible (x : String) := JsProof.identifier x || x == "eval" || x == "arguments"

def names : Input → Option (List String)
  | [] => some []
  | [.word x] => do guard (eligible x);return [x]
  | .word x :: .comma :: tail => do
    guard (eligible x)
    return x :: (← names tail)
  | _ => none

def directive (s : Text) :=
  decide (s.take 13 = ascii "'use strict';") || decide (s.take 13 = ascii "\"use strict\";")

theorem exact_directive (s : Text) :
    directive s = true ↔ s.take 13 = ascii "'use strict';" ∨
      s.take 13 = ascii "\"use strict\";" := by
  rw [directive,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]

def rest (s : Text) := if directive s then s.drop 13 else s

inductive Statement where
  | empty | bareReturn | zero | read (name : String) | withScope
  deriving Repr, Lean.ToExpr

def statement (params : List String) (s : Text) : Input → Option Statement
  | [] => some .empty
  | [.word "return",.semi] => some .bareReturn
  | [.word "return",.number 0,.semi] => do
    guard (s.count 48 == 1)
    return .zero
  | [.word "return",.word x,.semi] => do
    guard (params.contains x)
    return .read x
  | [.word "with",.lp,.lc,.rc,.rp,.lc,.rc] => some .withScope
  | _ => none

structure Parsed where
  formals : List String
  strict : Bool
  body : Statement

def readSource (src : Source) : Option Parsed := do
  guard (decide (src.parameters.length + src.body.length + 32 ≤ 9007199254740991))
  let params ← DynamicFunction.inner src.parameters
  let xs ← names params
  let body ← DynamicFunction.inner (rest src.body)
  return ⟨xs,directive src.body,← statement xs (rest src.body) body⟩

def Decodes (src : Source) (p : Parsed) : Prop :=
  src.parameters.length + src.body.length + 32 ≤ 9007199254740991 ∧
  ∃ params body, DynamicFunction.inner src.parameters = some params ∧
    names params = some p.formals ∧ p.strict = directive src.body ∧
    DynamicFunction.inner (rest src.body) = some body ∧
    statement p.formals (rest src.body) body = some p.body

theorem decoded {src : Source} {p : Parsed} (ok : readSource src = some p) :
    Decodes src p := by
  obtain ⟨bound,a⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨params,read,b⟩ := Objects.Assign.bind_some_iff.mp a
  obtain ⟨xs,parameter,c⟩ := Objects.Assign.bind_some_iff.mp b
  obtain ⟨body,lex,d⟩ := Objects.Assign.bind_some_iff.mp c
  obtain ⟨result,stat,finish⟩ := Objects.Assign.bind_some_iff.mp d
  cases finish
  exact ⟨of_decide_eq_true bound,params,body,read,parameter,rfl,lex,stat⟩

end JsProof.Test262.DynamicFormals

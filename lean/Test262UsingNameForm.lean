import Test262FunctionMetadataHeap
import Test262UsingRun

/-!
A binding supplies a name hint only to an anonymous function definition. Parentheses around an initializer preserve eligibility. A comma expression does not. The static name method is installed after the class constructor receives its initial name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingName
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)

open FunctionMetadata (FunctionValue ascii)
open UsingRun (Ticket)

inductive Form where
  | arrow | regular | generator | cover | classes
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  async : Bool
  form : Form
  opposite : List Text
  expected : Text
  deriving Repr, Lean.ToExpr

structure Binding where
  name : String
  value : FunctionValue
  overrideName : Bool := false

def Form.focus : Form → String
  | .arrow => "arrow"
  | .regular => "fn"
  | .generator => "gen"
  | .cover => "cover"
  | .classes => "cls"

def Form.bindings : Form → List Binding
  | .arrow => [⟨"arrow",⟨.arrow,none,[],true⟩,false⟩]
  | .regular => [⟨"xFn",⟨.regular,some "x",[],false⟩,false⟩,
      ⟨"fn",⟨.regular,none,[],true⟩,false⟩]
  | .generator => [⟨"xGen",⟨.generator,some "x",[],false⟩,false⟩,
      ⟨"gen",⟨.generator,none,[],true⟩,false⟩]
  | .cover => [⟨"xCover",⟨.regular,none,[],false⟩,false⟩,
      ⟨"cover",⟨.regular,none,[],true⟩,false⟩]
  | .classes =>
    [⟨"xCls",⟨.classValue,some "x",[],false⟩,false⟩,
      ⟨"cls",⟨.classValue,none,[],true⟩,false⟩,
      ⟨"xCls2",⟨.classValue,none,[],true⟩,true⟩]

def Form.negative : Form → List String
  | .arrow => []
  | .regular => ["xFn"]
  | .generator => ["xGen"]
  | .cover => ["xCover"]
  | .classes => ["xCls","xCls2"]

def Binding.object (b : Binding) (parent : ObjectId) : Object :=
  {b.value.slots (ascii b.name) .data with prototype:=some parent}

theorem nameSlot (b : Binding) (parent : ObjectId) :
    (b.object parent).own (key "name") = some (.data
      (FunctionMetadata.textValue (b.value.title (ascii b.name) .data)) false false true) := by
  exact FunctionMetadata.slots_name b.value _ _

theorem title (n : String) (k : FunctionMetadata.Kind) :
    FunctionMetadata.FunctionValue.title ⟨k,none,[],true⟩ (ascii n) .data = ascii n ∧
    FunctionMetadata.FunctionValue.title ⟨k,none,[],false⟩ (ascii n) .data = [] ∧
    FunctionMetadata.FunctionValue.title ⟨k,some "x",[],true⟩ (ascii n) .data = ascii "x" :=
  ⟨rfl,rfl,rfl⟩

structure Bound where
  name : String
  ticket : Ticket

def locate : List Bound → String → Option ObjectId
  | [],_ => none
  | b::bs,x => if b.name = x then some b.ticket.receiver else locate bs x

end JsProof.Test262.UsingName

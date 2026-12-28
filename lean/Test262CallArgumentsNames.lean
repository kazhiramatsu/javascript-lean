import Test262CallArgumentsBinding

/-!
Restricted identifiers and duplicates are parsed only for sloppy Functions. The optional trailing comma never increases the expected arity. Global eval initially names a configurable built-in and parameter eval is an independent binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallArguments
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open Objects.Assign (indexKey lengthKey)
open Objects.Arguments (Binding visible size)
open ArgumentScripts (withMethods calleeDescriptor calleeKey)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open Values (Text)
open FunctionReturn (Frame Env enter)

namespace Names

inductive Definition
  | globalArguments | globalEval | parameterArguments | parameterEval | duplicate (trailing : Bool)
  deriving Lean.ToExpr

def name : Definition → String
  | .globalArguments => "arguments"
  | .globalEval => "eval"
  | _ => "foo"

def formal : Definition → List String
  | .parameterArguments => ["arguments"]
  | .parameterEval => ["eval"]
  | .duplicate _ => ["a","a"]
  | _ => []

def global : Object := {properties := [hidden "eval" (.object 4) true true]}

def realm := (FunctionNew.start.allocate (fn 1 "eval" 1)).2

def declare (strict : Bool) (d : Definition) : Option (Object × Store) := do
  guard (!strict)
  let (i,h) := FunctionNew.ordinary realm (name d) (formal d).length
  let g ← Objects.Properties.define global (key (name d))
    {value := some (.object i),writable := some true,enumerable := some true,configurable := some false}
  pure (g,h)

def observe (strict : Bool) (d : Definition) : Option (List V) := do
  let (g,h) ← declare strict d
  let .object i ← VariableGlobal.value g (.name (name d)) | none
  let (.normal x,_) ← Objects.get inaccessible h i (key "name") (.object i) 1 | none
  let (.normal n,_) ← Objects.get inaccessible h i lengthKey (.object i) 1 | none
  pure [.object i,x,n]

theorem actual (d : Definition) :
    observe false d = some [.object 6,str (name d),num (formal d).length] ∧
      declare true d = none := by
  cases d <;> exact ⟨rfl,rfl⟩

theorem replacement :
    global.own (key "eval") = some (.data (.object 4) true false true) ∧
      ∃ g h, declare false .globalEval = some (g,h) ∧
        g.own (key "eval") = some (.data (.object 6) true true false) ∧
        h.node 4 = some (fn 1 "eval" 1) := ⟨rfl,_,_,rfl,rfl,rfl⟩

def paramCall (strict : Bool) (value : V) : Option (List V) := do
  let (g,_) ← declare strict .parameterEval
  let original ← VariableGlobal.value g (.name "eval")
  let outer := [("eval",original),("evalValue",value),("exprCallCount",num 0)]
  let active := enter strict ["eval"] [value] outer
  let formalValue ← active.get "eval"
  let argument ← active.get "evalValue"
  let next ← LexicalInit.plusOne (← active.get "exprCallCount")
  pure [flag (decide (formalValue = argument)),next,← VariableGlobal.value g (.name "eval")]

theorem live (id : ObjectId) :
    paramCall false (.object id) = some [flag true,num 1,.object 4] := by
  have eq : decide ((Objects.Value.object id) = (.object id)) = true := decide_eq_true rfl
  change some [flag (decide (Objects.Value.object id = Objects.Value.object id)),_,_] = _
  rw [eq]
  kernel_rfl

def add (strict : Bool) (h : FunctionReturn.World) (x : String) :=
  let (id,t) := FunctionReturn.declare h x ⟨.constant .undef,strict,[]⟩
  {t with extra := {t.extra with globals := FunctionAlias.Copy.createGlobal h.extra.globals x (.object id)}}

def built (strict : Bool) :=
  add strict (add strict (add strict (add strict (FunctionNew.base {}) "x") "y") "z") "w"

def emptyCalls (strict : Bool) : Option (List V) := do
  let h := built strict
  let x ← FunctionResolution.Last.call h "x"
  let y ← FunctionResolution.Last.call h "y"
  let z ← FunctionResolution.Last.call h "z"
  let w ← FunctionResolution.Last.call h "w"
  pure [x,y,z,w]

theorem separates (strict : Bool) :
    emptyCalls strict = some [.undef,.undef,.undef,.undef] ∧
      FunctionResolution.Last.resolve (built strict) "x" = some 5 ∧
      FunctionResolution.Last.resolve (built strict) "y" = some 7 ∧
      FunctionResolution.Last.resolve (built strict) "z" = some 9 ∧
      FunctionResolution.Last.resolve (built strict) "w" = some 11 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Names

end JsProof.Test262.CallArguments

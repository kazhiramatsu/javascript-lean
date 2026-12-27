import ObjectStringRequire
import Test262StringEditionRealm
import Test262StringRegExpRealm

/-! Projection of the observed String method and its inherited
Function.prototype.call. The symbol-keyed iterator is declared by
§22.1.3.36. Locale-sensitive methods start with the same check in
ECMA-262 and ECMA-402 (2025) §§20.1.1–3. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000

namespace JsProof.Test262.StringGuard
open Objects
open StringScripts (World proto getter)
open PrimitiveHome (key)

inductive Method where
  | protocol (m : Strings.Protocol.Method)
  | normalize | localeCompare | lower | upper | localeLower | localeUpper | iterator
  deriving Repr, Lean.ToExpr, DecidableEq

def Method.name : Method → String
  | .protocol m => StringEdition.methodName m
  | .normalize => "normalize"
  | .localeCompare => "localeCompare"
  | .lower => "toLowerCase"
  | .upper => "toUpperCase"
  | .localeLower => "toLocaleLowerCase"
  | .localeUpper => "toLocaleUpperCase"
  | .iterator => "[Symbol.iterator]"

def Method.arity : Method → Nat
  | .protocol m => StringEdition.arity m
  | .localeCompare => 1
  | _ => 0

def Method.property : Method → Key
  | .iterator => .symbol Symbols.Constant.iterator.id
  | m => key m.name

def Listed (m : Method) : Prop := match m with
  | .iterator => m.property = Key.symbol Symbols.Constant.iterator.id ∧ m.arity = 0
  | _ => Properties.Method.mk ["String","prototype"] m.name m.name m.arity ∈
      Properties.standard "String"

theorem listed (m : Method) : Listed m := by
  cases m with
  | iterator => exact ⟨rfl,rfl⟩
  | protocol m => exact StringEdition.listed m
  | normalize => exact StringPosition.listed 4 rfl
  | localeLower => exact StringPosition.listed 5 rfl
  | localeUpper => exact StringPosition.listed 6 rfl
  | lower => exact StringPosition.listed 7 rfl
  | upper => exact StringPosition.listed 9 rfl
  | localeCompare => exact StringPosition.listed 24 rfl

def function : Object := proto 26
def functionPrototype : Object := proto 0 [(key "call",BoxedBrand.link 27)]
def origin (m : Method) := StringScripts.boxPrototype 13 [(m.property,BoxedBrand.link 25)]

def initial (m : Method) : StringRegExp.Realm :=
  let h := StringRegExp.firstHeap.setNode 13 (origin m)
  ⟨{h with nodes := h.nodes ++ [function,functionPrototype,{}]},[]⟩

def Standard (m : Method) (h : World) :=
  h.node 13 = some (origin m) ∧ h.node 25 = some function ∧
    h.node 26 = some functionPrototype

theorem pristine (m : Method) : Standard m (initial m).heap := ⟨rfl,rfl,rfl⟩

theorem stable (ok : Standard m h) (o : Object) : Standard m (h.allocate o).2 :=
  ⟨Heap.allocate_preserves ok.1 o,Heap.allocate_preserves ok.2.1 o,
    Heap.allocate_preserves ok.2.2 o⟩

def Methods (m : Method) (h : World) :=
  Listed m ∧
  Properties.Method.mk ["Function","prototype"] "call" "call" 1 ∈ Properties.standard "Function" ∧
  Get getter h 13 m.property (.object 13) 3 (.normal (.object 25),h) ∧
  Get getter h 25 (key "call") (.object 25) 3 (.normal (.object 27),h)

theorem own (m : Method) : (origin m).own m.property = some (BoxedBrand.link 25) := by
  cases m with
  | protocol p => cases p <;> rfl
  | _ => rfl

theorem methods (ok : Standard m h) : Methods m h := by
  refine ⟨listed m,StringPosition.listed 2 rfl,?_,?_⟩
  · exact ⟨some ⟨13,BoxedBrand.link 25⟩,.own ok.1 (own m),.data⟩
  · exact ⟨some ⟨26,BoxedBrand.link 27⟩,.parent ok.2.1 rfl rfl (.own ok.2.2 rfl),.data⟩

end JsProof.Test262.StringGuard

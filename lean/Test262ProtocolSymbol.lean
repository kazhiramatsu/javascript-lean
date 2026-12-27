import Test262StringGuardRealm
import Test262Properties

/-! ES2025 §§18, 22.1.3.36 and 22.2.6.8–9, 11–12, 14. The
bracketed text names the function. The holder's property key is
always the actual well-known symbol. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ProtocolSymbols
open Objects
open Objects.Strings.Protocol (Hook)
open PrimitiveHome (key)
open JsProof.Test262.Properties (Site Field)

inductive Method where
  | iterator
  | regexp (hook : Hook)
  deriving Repr, Lean.ToExpr, DecidableEq

def Method.root : Method → String
  | .iterator => "String"
  | .regexp _ => "RegExp"

def Method.constant : Method → Symbols.Constant
  | .iterator => .iterator
  | .regexp hook => StringEdition.identifierOf hook

def Method.property (m : Method) : Key := .symbol m.constant.id

def Method.arity : Method → Nat
  | .iterator => 0
  | .regexp .replace | .regexp .split => 2
  | .regexp _ => 1

def Method.label (m : Method) := "[Symbol." ++ m.constant.name ++ "]"

def Method.entry (m : Method) : JsProof.Test262.Properties.Method :=
  ⟨[m.root,"prototype"],m.label,m.label,m.arity⟩

def Method.site (m : Method) (field : Field) : Site := ⟨m.entry,field⟩

def resolve : String → String → Option Method
  | "String","iterator" => some .iterator
  | "RegExp","match" => some (.regexp .matching)
  | "RegExp","matchAll" => some (.regexp .matchAll)
  | "RegExp","replace" => some (.regexp .replace)
  | "RegExp","search" => some (.regexp .search)
  | "RegExp","split" => some (.regexp .split)
  | _,_ => none

theorem listed (m : Method) :
    resolve m.root m.constant.name = some m ∧ m.entry.length ≤ 2^53 ∧
      m.entry.decodes = true := by
  cases m with
  | iterator => exact ⟨rfl,by decide,rfl⟩
  | regexp h => cases h <;> exact ⟨rfl,by decide,rfl⟩

theorem string_member :
    Method.iterator.property = StringGuard.Method.iterator.property ∧
    Method.iterator.label = StringGuard.Method.iterator.name ∧
    Method.iterator.arity = StringGuard.Method.iterator.arity := ⟨rfl,rfl,rfl⟩

def function (m : Method) : Object :=
  {prototype := some 3,
   properties := [(key "name",(m.site .name).descriptor 2),
    (key "length",(m.site .length).descriptor 2)]}

def holder (m : Method) : Object :=
  {prototype := some 0,
   properties := [(m.property,(m.site .method).descriptor 2)]}

def ctor : Object :=
  {prototype := some 3,
   properties := [(key "prototype",.data (.object 1) false false false)]}

def symbols (m : Method) : Object :=
  {prototype := some 3,
   properties := [(key m.constant.name,.data (.symbol m.constant.id) false false false)]}

def global (m : Method) : Object :=
  {prototype := some 0,
   properties := [(key m.root,BoxedBrand.link 4),(key "Symbol",BoxedBrand.link 5)]}

def initial (m : Method) : Heap Unit :=
  ⟨[{},holder m,function m,{prototype := some 0},ctor,symbols m,global m],()⟩

def Lookup (m : Method) (h : Heap Unit) (call : Calls Unit) :=
  Get call h 6 (key m.root) (.object 6) 1 (.normal (.object 4),h) ∧
    Get call h 4 (key "prototype") (.object 4) 1 (.normal (.object 1),h) ∧
    Get call h 6 (key "Symbol") (.object 6) 1 (.normal (.object 5),h) ∧
    Get call h 5 (key m.constant.name) (.object 5) 1 (.normal (.symbol m.constant.id),h) ∧
    Get call h 1 m.property (.object 1) 1 (.normal (.object 2),h)

theorem lookup (m : Method) (call : Calls Unit) : Lookup m (initial m) call := by
  cases m with
  | iterator =>
    exact ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩
  | regexp h =>
    cases h <;>
      exact ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

end JsProof.Test262.ProtocolSymbols

import Test262FunctionBuiltinPrototypeClass

/-! The global functions in this domain and Math methods have only
ordinary metadata in the projected view. Unlike constructors they lack
a prototype data property. Their common Function.prototype and
Object.prototype chain also lacks this key. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBuiltinPrototype
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Properties (Method Table intrinsicArity standard)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open Values (Number)

def func (s : String) : Method := ⟨["globalThis"],s,s,(intrinsicArity s).getD 0⟩
def functionPrototype : Method := ⟨["Function"],"prototype","",0⟩
def functions := ["eval","isFinite","isNaN","parseFloat","parseInt",
  "decodeURI","decodeURIComponent","encodeURI","encodeURIComponent"]
def globals := functions.map func

def ordinary (m : Method) : Object :=
  {prototype:=some 1,properties:=[
    (key "length",FunctionSurface.info (num m.length)),
    (key "name",FunctionSurface.info (FunctionSurface.str m.name))]}

def chain (m : Method) : Store :=
  ⟨[protoNode 2 none,protoNode 3,classNode 0,classNode 1,ordinary m],()⟩

def Absent (h : Store) (i : ObjectId) :=
  ∃ o, h.node i = some o ∧ o.own link = none ∧
    Get FunctionSurface.call h i link (.object i) 3 (.normal .undef,h)

theorem function_proto : Absent realm 1 :=
  ⟨_,rfl,rfl,get_iff.mpr rfl⟩

theorem omitted (m : Method) : Absent (chain m) 4 :=
  ⟨_,rfl,rfl,get_iff.mpr rfl⟩

def Intrinsic (m : Method) :=
  m.owner = ["globalThis"] ∧ intrinsicArity m.key = some m.length ∧ Absent (chain m) 4

def validGlobal (m : Method) :=
  decide (m.owner = ["globalThis"] ∧ intrinsicArity m.key = some m.length)

theorem listed (m : Method) (hit : m ∈ globals) : Intrinsic m :=
  let proved := of_decide_eq_true (p:=m.owner = ["globalThis"] ∧ intrinsicArity m.key = some m.length)
    (all_found (test:=validGlobal) (xs:=globals) rfl m hit)
  ⟨proved.1,proved.2,omitted m⟩

end JsProof.Test262.FunctionBuiltinPrototype

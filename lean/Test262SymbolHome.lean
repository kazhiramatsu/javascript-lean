import Test262SymbolIdentity

/-! The two pristine globals have different Symbol constructors.
Their methods are distinct function objects. Each well-known value
is a non-writable, non-enumerable, non-configurable data property. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000
set_option maxHeartbeats 1200000

namespace JsProof.Test262.Symbols
open Objects
open BigIntMethod (Origin)
open PrimitiveHome (address contents key)

inductive Method where
  | intern | keyFor
  deriving DecidableEq, Repr, Lean.ToExpr

def Method.name : Method → String
  | .intern => "for"
  | .keyFor => "keyFor"

def Method.id : Method → Origin → ObjectId
  | .intern,.current => 20
  | .keyFor,.current => 21
  | .intern,.foreign => 22
  | .keyFor,.foreign => 23

theorem method_registered (m : Method) :
    Properties.Method.mk ["Symbol"] m.name m.name 1 ∈ Properties.standard "Symbol" := by
  cases m with
  | intern => exact .head _
  | keyFor => exact .tail _ (.head _)

def Constant.data (c : Constant) :=
  (key c.name,Descriptor.data (.symbol c.id) false false false)

def Method.data (r : Origin) (m : Method) :=
  (key m.name,Descriptor.data (.object (m.id r)) true false true)

def constructor (r : Origin) : Object :=
  {prototype := some (address r .functionProto),properties :=
    [(key "prototype",.data (.object (address r .symbolProto)) false false false),
     Method.data r .intern,Method.data r .keyFor] ++ constants.map Constant.data}

def body (r : Origin) : Object := {prototype := some (address r .functionProto)}

def nodes (r : Origin) :=
  (PrimitiveHome.block r).set 8 (constructor r)

def world : Heap Unit :=
  ⟨nodes .current ++ nodes .foreign ++
    [body .current,body .current,body .foreign,body .foreign],()⟩

theorem slot (r : Origin) :
    world.node (address r .symbol) = some (constructor r) := by cases r <;> rfl

theorem own_constant (r : Origin) (c : Constant) :
    (constructor r).own (key c.name) = some (.data (.symbol c.id) false false false) := by
  cases c <;> rfl

theorem own_method (r : Origin) (m : Method) :
    (constructor r).own (key m.name) = some (.data (.object (m.id r)) true false true) := by
  cases m <;> rfl

theorem read_constant (r : Origin) (c : Constant) (call : Calls Unit) :
    Get call world (address r .symbol) (key c.name) (.object (address r .symbol)) 1
      (.normal (.symbol c.id),world) :=
  ⟨_,.own (slot r) (own_constant r c),.data⟩

theorem allocated (r : Origin) (m : Method) :
    world.node (m.id r) = some (body r) := by cases r <;> cases m <;> rfl

theorem separate (m n : Method) : m.id .current ≠ n.id .foreign := by
  cases m <;> cases n <;> decide

theorem read_method (r : Origin) (m : Method) (call : Calls Unit) :
    Get call world (address r .symbol) (key m.name) (.object (address r .symbol)) 1
      (.normal (.object (m.id r)),world) :=
  ⟨_,.own (slot r) (own_method r m),.data⟩

theorem binding (r : Origin) (call : Calls Unit) :
    Get call world (address r .global) (key "Symbol") (.object (address r .global)) 1
      (.normal (.object (address r .symbol)),world) := by
  have root : world.node (address r .global) = some (contents r .global) := by cases r <;> rfl
  exact ⟨_,.own (d:=PrimitiveHome.link r .symbol) root rfl,.data⟩

end JsProof.Test262.Symbols

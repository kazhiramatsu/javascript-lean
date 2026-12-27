import Test262SymbolPrototype
import Test262IntrinsicOwnMaterialize

/-! The readings of %Symbol.prototype% and its symbol-keyed function
are derived from the ordinary prototype and function objects. Data
fields use the existing propertyHelper.js proof of write, readback
and deletion. The description accessor takes a different path. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SymbolDescriptor
open Objects SymbolPrototype
open PrimitiveHome (key address)
open Values (Number)

inductive Site where
  | method | name | arity
  deriving Repr, Lean.ToExpr

def Site.owner : Site → ObjectId
  | .method => protoId
  | .name | .arity => Member.toPrimitive.id

def Site.node : Site → Object
  | .method => prototype
  | .name | .arity => Member.toPrimitive.fn

def Site.key : Site → Key
  | .method => Member.toPrimitive.key
  | .name => PrimitiveHome.key "name"
  | .arity => PrimitiveHome.key "length"

def Site.value : Site → Objects.Value
  | .method => .object Member.toPrimitive.id
  | .name => .primitive (.text Member.toPrimitive.name)
  | .arity => .primitive (.number (Number.ofNat Member.toPrimitive.arity))

def Site.trial : Site → Objects.Value
  | .arity => .primitive (.number (Number.ofNat 0))
  | _ => .primitive (.text (Assignments.ascii "unlikelyValue"))

theorem distinct (s : Site) : s.value ≠ s.trial := by cases s <;> decide

theorem data (s : Site) :
    initial.node s.owner = some s.node ∧ s.node.own s.key = some (.data s.value false false true) := by
  cases s <;> exact ⟨rfl,rfl⟩

theorem primitive_method (call : Calls Slots) :
    Get call initial protoId Member.toPrimitive.key (.object protoId) 1
      (.normal (.object Member.toPrimitive.id),initial) :=
  ⟨_,.own (data .method).1 (data .method).2,.data⟩

theorem probed (s : Site) (call : Calls Slots) :
    ∃ after, Properties.Probed call initial s.owner s.key s.value s.trial false after :=
  Properties.probed call (data s).1 (data s).2 (distinct s)

-- The descriptor query allocates an ordinary object. Even the missing
-- writable field has a genuine ordinary read through Object.prototype.
def objectProto := address .current .objectProto
def record := IntrinsicOwn.materialize objectProto Member.description.desc
def result := (initial.allocate record).2
def recordId := (initial.allocate record).1

theorem query :
    IntrinsicOwn.getOwnDescriptor initial protoId objectProto Member.description.key =
      some (.normal (.object recordId),result) ∧
    IntrinsicOwn.Fresh initial result objectProto recordId Member.description.desc :=
  ⟨rfl,IntrinsicOwn.created _ _ _⟩

theorem fields :
    IntrinsicOwn.Reads result recordId IntrinsicOwn.Part.setter.key .undef ∧
    IntrinsicOwn.Reads result recordId IntrinsicOwn.Part.getter.key (.object Member.description.id) ∧
    IntrinsicOwn.Present result recordId IntrinsicOwn.Part.writable.key false :=
  ⟨query.2.read (f:=.setter) rfl,query.2.read (f:=.getter) rfl,query.2.present (f:=.writable) rfl⟩

theorem writable (call : Calls Slots) :
    Get call result recordId IntrinsicOwn.Part.writable.key (.object recordId) 2
      (.normal .undef,result) :=
  ⟨_,.parent query.2.result rfl rfl (.missing (o:={}) rfl rfl rfl),.absent⟩

theorem description_node :
    result.node protoId = some prototype ∧
    prototype.own Member.description.key = some (.accessor (some Member.description.id) none false true) :=
  ⟨query.2.preserves rfl,desc .description⟩

theorem hidden :
    ¬ Properties.Enumerates result protoId Member.description.key := by
  intro visible
  cases visible with
  | own node hit yes =>
    cases Option.some.inj (description_node.1.symm.trans node)
    cases Option.some.inj (description_node.2.symm.trans hit)
    cases yes
  | parent node missing =>
    cases Option.some.inj (description_node.1.symm.trans node)
    rw [description_node.2] at missing;cases missing

-- Only the enumerable and configurable fields were supplied.
-- isWritable and Get on the prototype's accessor must not run.
theorem deleted :
    ∃ after final,
      Properties.delete result protoId Member.description.key = some (.normal true,after) ∧
      after.node protoId = some final ∧ final.own Member.description.key = none := by
  obtain ⟨deletion,node,absent⟩ :=
    Properties.delete_present description_node.1 description_node.2 rfl
  exact ⟨_,_,deletion,node,absent⟩

end JsProof.Test262.SymbolDescriptor

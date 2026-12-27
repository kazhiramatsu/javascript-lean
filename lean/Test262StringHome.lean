import Test262BoxedMethod

/-! Two disjoint sets of String, Function.prototype.call and TypeError
identities. The selected projection contains a single receiver and its
pristine intrinsic prototypes. A separate profile enables createRealm. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.StringHome
open Objects
open BigIntMethod (Origin)
open PrimitiveHome (key)
open BoxedBrand (link constructorNode)
open Values (Text)

inductive Member where
  | toString | valueOf
  deriving Repr, Lean.ToExpr, DecidableEq

def Member.native : Member → BoxedBrand.Method
  | .toString => .stringText
  | .valueOf => .stringValue

def Member.name (m : Member) := m.native.name

structure Ref where
  origin : Origin
  member : Member
  deriving Repr, Lean.ToExpr

def offset : Origin → ObjectId
  | .current => 0
  | .foreign => 11

def Ref.id (r : Ref) := offset r.origin + (match r.member with | .toString => 3 | .valueOf => 4)
def error (o : Origin) := offset o + 7
def proto (o : Origin) := offset o + 2
def base (o : Origin) := offset o + 9
def concat (o : Origin) := offset o + 10
def receiver : ObjectId := 22
def arrayProto : ObjectId := 23
def userFn : ObjectId := 24

def global (o : Origin) : Object :=
  {properties := [(key "String",link (offset o+1)),(key "TypeError",link (error o))]}

def stringPrototype (o : Origin) : Object :=
  {prototype := some (base o),properties :=
    [(key "toString",link (offset o + 3)),(key "valueOf",link (offset o + 4)),
     (key "concat",link (concat o))]}

def function (o : Origin) : Object := {prototype := some (offset o + 5)}

def functionPrototype (o : Origin) : Object :=
  {prototype := some (base o),properties := [(key "call",link (offset o+6))]}

def errorPrototype (o : Origin) : Object :=
  {properties := [(key "constructor",link (error o))]}

def block (o : Origin) :=
  [global o,constructorNode (proto o),stringPrototype o,function o,function o,
   functionPrototype o,function o,constructorNode (offset o+8),errorPrototype o,{},function o]

abbrev World := Heap BoxedBrand.Slots

def world (node : Object) (payload : Option Text := none) : World :=
  let slots : BoxedBrand.Slots := [(proto .current,.text []),(proto .foreign,.text [])]
  ⟨block .current ++ block .foreign ++ [node,{},function .current],
    match payload with
    | some units => (receiver,.text units) :: slots
    | none => slots⟩

def plain (fields : List (Key × Descriptor) := []) : Object :=
  {prototype := some (base .current),properties := fields}

def wrapper (s : Text) : Object :=
  {prototype := some (proto .current),properties := (BoxedBrand.Receiver.string s).entries}

def Read (h : World) (i : ObjectId) (name : String) (id : ObjectId) (fuel := 1) : Prop :=
  ∀ call : Calls BoxedBrand.Slots, Get call h i (key name) (.object i) fuel (.normal (.object id),h)

structure Linked (h : World) (r : Ref) : Prop where
  binding : Read h (offset r.origin) "String" (offset r.origin + 1)
  prototype : Read h (offset r.origin+1) "prototype" (proto r.origin)
  method : Read h (proto r.origin) r.member.name r.id
  call : Read h r.id "call" (offset r.origin+6) 2
  typeError : Read h (offset r.origin) "TypeError" (error r.origin)

theorem linked (node : Object) (payload : Option Text) (r : Ref) :
    Linked (world node payload) r := by
  have root : (world node payload).node (offset r.origin) = some (global r.origin) := by
    cases r.origin <;> rfl
  have ctor : (world node payload).node (offset r.origin+1) =
      some (constructorNode (proto r.origin)) := by cases r.origin <;> rfl
  have method : (world node payload).node (proto r.origin) = some (stringPrototype r.origin) := by
    cases r.origin <;> rfl
  have fn : (world node payload).node r.id = some (function r.origin) := by
    cases r with | mk o m => cases o <;> cases m <;> rfl
  have parent : (world node payload).node (offset r.origin+5) = some (functionPrototype r.origin) := by
    cases r.origin <;> rfl
  refine ⟨fun _ => ⟨_,.own (d:=link (offset r.origin+1)) root rfl,.data⟩,
    fun _ => ⟨_,.own (d:=.data (.object (proto r.origin)) false false false) ctor rfl,.data⟩,
    fun _ => ⟨_,.own (d:=link r.id) method ?_,.data⟩,
    fun _ => ⟨_,.parent fn rfl rfl (.own (d:=link (offset r.origin+6)) parent rfl),.data⟩,
    fun _ => ⟨_,.own (d:=link (error r.origin)) root rfl,.data⟩⟩
  cases r with | mk o m => cases m <;> rfl

theorem error_separate : error .current ≠ error .foreign := by decide

theorem member_separate (a b : Member) :
    (Ref.mk .current a).id ≠ (Ref.mk .foreign b).id := by cases a <;> cases b <;> decide

theorem concat_read (node : Object) (s : Option Text) :
    Read (world node s) (proto .current) "concat" (concat .current) :=
  fun _ => ⟨_,.own (o:=stringPrototype .current) (d:=link (concat .current)) rfl rfl,.data⟩

theorem slot (s : Text) :
    BoxedBrand.slot (world (wrapper s) (some s)).extra receiver = some (.text s) := rfl

theorem no_slot (node : Object) :
    BoxedBrand.slot (world node).extra receiver = none := rfl

end JsProof.Test262.StringHome

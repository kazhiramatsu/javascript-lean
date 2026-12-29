import Test262HTMLDDAIterator
import ObjectClassDefine
import ObjectHasInstance

/-! ClassDefinitionEvaluation distinguishes the constructibility
of the superclass from the type of a successful prototype read. The
HTMLDDA slot is callable and lacks [[Construct]]. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDAHeritage
open Objects
open GeneratorMeta (V key)
open HTMLDDAGetMethod (Trace World slot initial root tag logEvent)
open ClassDefinition (Parent Heritage select Selected select_iff skipped through_get
  install Defined install_iff)

inductive Program where
  | superclass (typeError : Bool) (expectedGets : Nat)
  | prototype (childMember parentMember : Bool)
  deriving Repr, Lean.ToExpr

def protoKey := key "prototype"
def symbol := Key.symbol Symbols.Constant.hasInstance.id
def fnProto : ObjectId := 3
def builtin : ObjectId := 4
def base : ObjectId := 5
def oldProto : ObjectId := 6
def subclassProto : ObjectId := 7
def subclass : ObjectId := 8

def rootFunctions : World := {initial with nodes := initial.nodes ++ [
    {prototype := some root,properties := [
      (symbol,.data (.object builtin) false false false)]},
    {prototype := some fnProto}]}

-- The two Scripts use separate heaps. In the negative case only
-- an accessor function is allocated after the intrinsic prefix.
def fn : Object := {prototype := some fnProto}
def accessor := (rootFunctions.allocate fn).2
def accessorId := rootFunctions.nodes.length
def desc := Descriptor.accessor (some accessorId) none false false
def installed := accessor.setNode slot (({prototype := some root} : Object).put protoKey desc)

def getterCalls : Calls Trace := fun i receiver args h =>
  if i = accessorId then (.normal .undef,logEvent h (.getter receiver))
  else HTMLDDAIterator.call i receiver args h

def readAccessor (h : World) (i : ObjectId) := Objects.get getterCalls h i protoKey (.object i) h.nodes.length

def rejectHost : Heritage Trace := ⟨fnProto,fun _ => false,readAccessor⟩

theorem skipped_read {S} (ops : Heritage S) (h : Heap S)
    (no : ops.constructor slot = false) :
    Selected ops h tag (.typeError,h) := select_iff.mp (skipped no)

theorem allowed_object {S} (ops : Heritage S) (h t : Heap S) (i : ObjectId)
    (yes : ops.constructor i = true)
    (got : ops.read h i = some (.normal tag,t)) :
    Selected ops h (.object i) (.normal ⟨i,some slot⟩,t) :=
  select_iff.mp (through_get yes got)

theorem would_call :
    Get getterCalls installed slot protoKey tag installed.nodes.length
      (.normal .undef,logEvent installed (.getter tag)) :=
  get_iff.mpr rfl

def reject : Option (Outcome Trace Parent) := do
  let (.normal _,t) ← install accessor slot protoKey desc | none
  select rejectHost t tag

def Rejected : Prop :=
  Defined accessor slot protoKey desc installed ∧
  Selected rejectHost installed tag (.typeError,installed) ∧
  reject = some (.typeError,installed) ∧ installed.extra = []

theorem rejected : Rejected :=
  ⟨install_iff.mp rfl,skipped_read rejectHost installed rfl,rfl,rfl⟩

end JsProof.Test262.HTMLDDAHeritage

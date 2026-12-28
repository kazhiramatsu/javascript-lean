import Test262ArraySizeRead

/-!
Ordinary descriptor objects have no observer effects. The checked
ToPropertyDescriptor call reads the supplied fields only. The initial
length lock, when present, is applied to the same array.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum word number Reader)
open IteratorCopy.Read (endAssertion endObject)
open Assign (lengthKey)
open Arrays
open Arrays.SetLength (Request Invoked Evaluated Applied)
open Objects.Properties (Fields)
open Assignments (ascii)

set_option exponentiation.threshold 4096
abbrev Memory := Heap Unit

def accessorId := 5

def localProto (ctor : Nat) :=
  ({} : Object).put (key "constructor") (.data (.object ctor) true false true)

def freshArray := Arrays.build (some 1) 0 []

def base : Memory :=
  ⟨[{},Arrays.build (some 0) 0 [],freshArray,localProto 4,{},{},{}],()⟩

def inert {S : Type} : Calls S :=
  fun _ _ _ h => (.throwValue (.primitive (.text (ascii "unexpected callback"))),h)

def bareCodec : Objects.Strings.Codec := ⟨fun _ => none,fun _ => none,fun _ => none⟩

def methods {S : Type} (rangeProto : ObjectId) : SetLength.Methods S where
  numbers := {
    codec := bareCodec
    conversion := {
      get := fun _ _ _ => none
      callable := fun _ _ => false
      call := fun _ _ _ _ => none
    }
    toPrimitive := Symbols.Constant.toPrimitive.id
    isRegExp := fun _ _ => none
  }
  descriptor := ⟨inert,fun _ i => decide (i = accessorId)⟩
  rangeProto := rangeProto

def Shape.fields : Shape → Fields
  | .value n b => {value:=some (.primitive (.number n)),configurable:=some b}
  | .configurable b => {configurable:=some b}
  | .enumerable b => {enumerable:=some b}
  | .writable b => {writable:=some b}
  | .getter => {getter:=some (some accessorId)}
  | .setter => {setter:=some (some accessorId)}

def putField (o : Object) (f : Objects.Properties.Field) (value : V) :=
  o.put f.key (.fresh value)

def Shape.desc (shape : Shape) : Object :=
  let o : Object := {prototype:=some 0}
  match shape with
  | .value n b => putField (putField o .value (.primitive (.number n))) .configurable
      (.primitive (.flag b))
  | .configurable b => putField o .configurable (.primitive (.flag b))
  | .enumerable b => putField o .enumerable (.primitive (.flag b))
  | .writable b => putField o .writable (.primitive (.flag b))
  | .getter => putField o .getter (.object accessorId)
  | .setter => putField o .setter (.object accessorId)

def lockAttr := Shape.writable false
def lockStart := (base.allocate lockAttr.desc).2
def sealedLength := lockStart.setNode 2 (freshArray.put lengthKey (lengthDesc 0 false))

theorem applied_lock :
    Invoked (methods 3) 2 (.define .object (.object 7)) lockStart
      (.normal (.object 2),sealedLength) ∧ sealedLength.node 2 =
        some (freshArray.put lengthKey (lengthDesc 0 false)) :=
  ⟨SetLength.invoked_iff.mp rfl,rfl⟩

def initial (lock : Bool) := if lock then sealedLength else base

def Attempt.prepare (a : Attempt) := (initial a.locked).allocate a.fields.desc

def Attempt.method (a : Attempt) : Objects.Properties.Method :=
  if a.expect = .refused then .reflect else .object

def Attempt.request (a : Attempt) := Request.define a.method (.object a.prepare.1)

theorem attributes (lock : Bool) (d : Shape) :
    let pair := (initial lock).allocate d.desc
    Objects.Properties.toDescriptor (methods 3).descriptor pair.2 pair.2.nodes.length
      (.object pair.1) = some (.normal d.fields,pair.2) := by
  cases lock <;> cases d <;> rfl

theorem definition {a : Attempt} {result : Outcome Unit Bool} :
    Evaluated (methods 3) 2 a.request a.prepare.2 result ↔
      Applied (methods 3).numbers 3 2 a.fields.fields a.prepare.2 result := by
  rw [← SetLength.evaluated_iff]
  unfold Attempt.request
  rw [SetLength.underlying]
  have attrs := attributes a.locked a.fields
  change Objects.Properties.toDescriptor (methods 3).descriptor a.prepare.2 a.prepare.2.nodes.length
      (.object a.prepare.1) = some (.normal a.fields.fields,a.prepare.2) at attrs
  rw [attrs]
  exact SetLength.applied_iff
end JsProof.Test262.ArraySize

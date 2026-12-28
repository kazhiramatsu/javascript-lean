import Test262TemporalZone
import ObjectDefineProperty

/-!
A projection of the pristine realm. Object 9 is PlainDateTime.prototype,
object 5 is PlainTime.prototype, 12 and 13 are distinct empty arrays,
14 is the accessor function and 15 is the descriptor literal. Replacing
the method preserves its old configurable and enumerable attributes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverride
open Objects Objects.Temporal
open Values (Text)
open GeneratorMeta (V key str ascii)
open TemporalNow.Fixture (prop)

structure Program where
  onRead : Text
  onCall : Text
  zone : Text
  expected : Family
  deriving Lean.ToExpr

def name := key "toPlainTime"
def native : Object := {properties := [prop "toPlainTime" 10]}
def shadow : Object := native.put name (.accessor (some 14) none false true)
def descriptor : Object := {properties := [(Properties.Field.getter.key,.fresh (.object 14))]}
def parentSlot (i : ObjectId) : Object :=
  {properties := [(key "prototype",.data (.object i) false false false)]}

def emptyArray := Arrays.build (some 11) 0 []
abbrev Trace := List Text
abbrev Store := Heap Trace

def frame (base : Object) : World Trace :=
  ⟨⟨[{properties := [prop "Now" 1,prop "PlainTime" 4,prop "PlainDateTime" 8]},
      {properties := [prop "plainTimeISO" 2,prop "timeZoneId" 3]},
      {},{},parentSlot 5,{},{},{},parentSlot 9,base,{}, {},emptyArray,emptyArray,{},descriptor],
      []⟩,fun _ => none,0⟩

abbrev initial := frame native
abbrev installed := frame shadow

def record (h : Store) (message : Text) : Store :=
  let xs := h.extra ++ [message]
  let actual := Arrays.build (some 11) xs.length (xs.map fun x => some (.primitive (.text x)))
  {h.setNode 12 actual with extra := xs}

/-- If a call goes through the overridden member, first log the Get,
then return the fresh ordinary function whose invocation logs a Call. -/
def hooks (p : Program) : Calls Trace := fun i _ _ h =>
  if i = 14 then
    let (j,u) := (record h p.onRead).allocate {}
    (.normal (.object j),u)
  else if i = 16 then (.normal .undef,record h p.onCall)
  else (.typeError,h)

def define (p : Program) :=
  Properties.defineProperty .object ⟨hooks p,fun _ id => id == 14⟩
    initial.heap 1 (.object 9) name (.object 15)

theorem literal : Arrays.literal (some 11) [] = some emptyArray := rfl

theorem target (s : Bool) : TemporalBuiltin.Resolved s initial.heap 0 9
    (.instanceProto "PlainDateTime") :=
  TemporalBuiltin.resolved s (.instanceProto (j := 8) ⟨_,rfl,rfl⟩ ⟨_,rfl,rfl⟩)

theorem replaced (p : Program) :
    define p = some (.normal (.object 9),installed.heap) ∧
    Properties.Applied native name {getter := some (some 14)} shadow ∧
    shadow.own name = some (.accessor (some 14) none false true) ∧
    installed.heap.extra = [] :=
  ⟨rfl,Properties.define_iff.mp rfl,rfl,rfl⟩

end JsProof.Test262.TemporalOverride

import Test262IntlSegmentsRealm
import ObjectStringConversion

/-!
Probe both metadata attributes through the shared property helper.
Other clients perform independent direct reads in a fresh realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegments
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntlConstruction (calls ctor proto plain)
open Intl.Segments (containing brand unbranded outside ToNumber Boundary)
open GeneratorMeta (ascii)

inductive Attr where
  | length | name
  deriving DecidableEq, Repr, Lean.ToExpr

def Attr.slot : Attr → DataProbe.Slot
  | .length => ⟨key "length",num 1,false,true⟩
  | .name => ⟨key "name",str "containing",false,true⟩

structure Probed (a : Attr) : Prop where
  own : member.own a.slot.key = some a.slot.descriptor
  value : IntlConstruction.access ready containingId a.slot.key a.slot.initial
  mutation : ∃ t, DataProbe.Outcome a.slot calls ready containingId t ∧
    DataProbe.After a.slot ready containingId t ∧
    ∀ u, DataProbe.Outcome a.slot calls ready containingId u → u = t

theorem probed (a : Attr) : Probed a := by
  have own : member.own a.slot.key = some a.slot.descriptor := by cases a <;> kernel_rfl
  refine ⟨own,get_iff.mpr ?_,DataProbe.executes a.slot calls (o:=member) ?_ own
    (by cases a <;> intro <;> rfl) ?_⟩
  · cases a <;> kernel_rfl
  · kernel_rfl
  · cases a <;> decide

inductive Receiver where
  | undefined | null | boolean | text | symbol | number | object | constructor | prototype
  deriving DecidableEq, Repr, Lean.ToExpr

def Receiver.value : Receiver → V
  | .undefined => .undef
  | .null => .primitive .null
  | .boolean => flag true
  | .text => str ""
  | .symbol => .symbol 13
  | .number => num 1
  | .object => .object ready.nodes.length
  | .constructor => .object ctor
  | .prototype => .object proto

def testing := (ready.allocate plain).2

def Rejected (text : Text) (x : Receiver) :=
  ∀ (index : V) (h : Store) (convert : ToNumber Unit) (locate : Boundary Unit),
    containing (storage text) x.value index h convert locate = some (.typeError,h)

theorem rejected (text : Text) (x : Receiver) : Rejected text x :=
  unbranded (slots:=storage text) (self:=x.value) (by cases x <;> rfl)

def minusOne : V := .primitive (.number (Number.ofInt (-1)))
def literalNumber : ToNumber Unit
  | h,.primitive (.number n) => some (.normal n,h)
  | _,_ => none

theorem genuine (text : Text) (locate : Boundary Unit) :
    containing (storage text) current minusOne testing literalNumber locate =
      some (.normal Objects.Value.undef,testing) := by
  apply outside (n:=Number.ofInt (-1)) (createdHere text).data rfl
  have n : ArraySearch.truncate (Number.ofInt (-1)) = .negative 0 := by kernel_rfl
  rw [n];rfl

end JsProof.Test262.IntlSegments

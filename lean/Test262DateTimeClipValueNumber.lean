import ObjectDateTimeClip
import Test262DateISORealm
import Test262DateValueSlot
import Test262DateRounding
import Test262DateFieldsCalendar
import ObjectStringConversion

/-!
The Number constructor's NaN data property, unboxed Boolean arguments,
numeric literals and a single rounded addition. The realm carries both
Date methods through each allocation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateTimeClipValue
open Objects Objects.Dates Values
open IntrinsicOwn (HasSlot Reads)
open GeneratorMeta (key)
open DateISORealm (realm)
open DateFields (Term number Numbered)
open Assign (bind_some_iff)

def numberObject : Object :=
  DateHintRealm.fn.put (key "NaN") (.data (.primitive (.number .nan)) false false false)
def initial := DateISORealm.world () [numberObject]

structure Ready (w : World Unit) : Prop where
  base : DateISORealm.Ready w
  nan : HasSlot w.heap 23 (key "NaN") (.data (.primitive (.number .nan)) false false false)
  method : TemporalBuiltin.ValueSlot w.heap 1 "valueOf" 18

theorem ready : Ready initial :=
  ⟨DateISORealm.ready _ _,⟨numberObject,rfl,Object.own_put _ _ _⟩,⟨DateJSONRealm.proto,rfl,rfl⟩⟩

theorem Ready.keep {w t} (pre : Ready w) (ext : w.extendsHeap t) : Ready t :=
  ⟨pre.base.keep ext,DateRealm.keeps ext pre.nan,DateRealm.keeps ext pre.method⟩

theorem Ready.value {w i e} (pre : Ready w) (obj : DateRealm.Holds realm w i e) :
    DateValueSlot.ValueRead realm 18 w i e := by
  obtain ⟨_,node,slot⟩ := pre.method
  refine ⟨obj,rfl,fun _ => ⟨_,Search.parent obj.node rfl rfl (.own node slot),.data⟩,?_⟩
  rw [DateValueSlot.invoke,obj.slot]
  rfl

inductive Input where
  | literal (term : Term)
  | sum (a b : Term)
  | flag (b : Bool)
  | nanProperty
  deriving Repr, Lean.ToExpr

def boolean : Bool → Number
  | false => .posZero
  | true => .ofNat 1

def eval : Input → Option Number
  | .literal a => number a
  | .sum a b => do ObjectBox.numeric false (← number a) (← number b)
  | .flag b => some (boolean b)
  | .nanProperty => some .nan

inductive Argument (w : World Unit) : Input → Number → Prop where
  | literal : Numbered a n → Argument w (.literal a) n
  | sum : Numbered a x → Numbered b y → DateRounding.Addition x y n → Argument w (.sum a b) n
  | flag : (∀ ops, Strings.toNumber ops w.heap (.primitive (.flag b)) =
      some (.normal n,w.heap)) → Argument w (.flag b) n
  | nan : Reads w.heap 23 (key "NaN") (.primitive (.number .nan)) →
      Argument w .nanProperty .nan

theorem argument {w a n} (pre : Ready w) (ok : eval a = some n) : Argument w a n := by
  cases a with
  | literal => exact .literal (DateFields.numbered ok)
  | sum =>
    unfold eval at ok
    obtain ⟨_,l,ok⟩ := bind_some_iff.mp ok
    obtain ⟨_,r,ok⟩ := bind_some_iff.mp ok
    exact .sum (DateFields.numbered l) (DateFields.numbered r) (DateRounding.addition ok)
  | flag b => cases ok; exact .flag (by cases b <;> intro ops <;> rfl)
  | nanProperty => cases ok; exact .nan (HasSlot.read pre.nan)

end JsProof.Test262.DateTimeClipValue

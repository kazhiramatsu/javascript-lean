import Test262TemporalOffsetTypesRealm

/-!
The object case follows GetMethod(@@toPrimitive), OrdinaryToPrimitive
with the string hint, and the inherited Object.prototype.toString.
The result is parsed as an offset. Valid signed offsets cannot reject.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOffsetTypes
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Action)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Global Caught Fault Part)
open TemporalCalendar (Sample Make)
open TemporalRound (Held Created Point)
open GeneratorMeta (V key ascii)
open TemporalZoneTypes (Plain Encoded encoded)
variable {S : Type} {w t u z : World S} {r : Realm} {te : TypeErrorInfo}
  {b : Entry} {p : Program} {strict : Bool} {v : V} {x : Text} {opt : Option Text}
  {i j k : ObjectId} {m : Method} {a : TemporalZoneBag.Kind} {fn : ObjectId}

def plainText := GeneratorMeta.str "[object Object]"

def Ordinary (w : World S) (r : Realm) (i : ObjectId) :=
  w.heap.node i = some {prototype := some r.objectProto} ∧ w.internal i = none

inductive Rejected (w : World S) (r : Realm) (nested : Bool) : V → Prop where
  | direct {v : V} : parseOffset v = some (expected nested v) →
      (∀ n, v = .symbol n → nested = true) → Rejected w r nested v
  | empty {i : ObjectId} : nested = true → Ordinary w r i → Rejected w r nested (.object i)

variable {nested : Bool} {sample : Sample}

theorem Rejected.more (h : Rejected w r nested v) (ext : w.extendsHeap t) :
    Rejected t r nested v := by
  cases h with
  | direct eq sym => exact .direct eq sym
  | empty ok node =>
    obtain ⟨obj,slot⟩ := node
    exact .empty ok ⟨(ext.2 _ _ obj).1,(ext.2 _ _ obj).2.trans slot⟩

theorem rejected (made : Make r w sample v t) (ok : admitted nested sample = true) :
    Rejected t r nested v := by
  cases made with
  | scalar =>
    refine .direct ?_ (fun n eq => by cases eq)
    rename_i x
    cases x with
    | text s =>
      change (ISO.numericOffset s).isNone = true at ok
      rw [parseOffset,ite_eq_left ok];rfl
    | undef => cases ok
    | _ => rfl
  | symbol => exact .direct rfl (fun _ _ => ok)
  | empty =>
    obtain ⟨_,node,slot,_⟩ := World.push_state w {prototype := some r.objectProto} none
    exact .empty ok ⟨node,slot⟩
  | duration => cases ok

inductive ToOffset (w : World S) (r : Realm) : V → Fault → Prop where
  | primitive {v : V} {f : Fault} : parseOffset v = some f → ToOffset w r v f
  | object {i printer : ObjectId} : TemporalWrong.Printable w r printer → Ordinary w r i →
      (∀ call, Conversion.Exotic.FromObject (TemporalWrong.display printer call)
        1 w.heap i (some .string) (.normal plainText,w.heap)) →
      parseOffset plainText = some .range → ToOffset w r (.object i) .range

theorem Rejected.convert (h : Rejected w r nested v) (home : Home r te fn b w) :
    ToOffset w r v (expected nested v) := by
  cases h with
  | direct eq _ => exact .primitive eq
  | empty eq empty =>
    obtain ⟨printer,hit⟩ := home.printable
    subst nested
    exact .object hit empty (TemporalWrong.plainPrint hit empty.1 rfl rfl rfl rfl) rfl

theorem numeric {x : Text} {n : Int} {f : Fault} (ok : ISO.numericOffset x = some n) :
    ¬ToOffset w r (.primitive (.text x)) f := by
  intro h
  cases h with
  | primitive bad => rw [parseOffset,ok] at bad;cases bad

theorem object_fault {f : Fault} (h : ToOffset w r (.object i) f) : f = .range := by
  cases h with
  | object => rfl
  | primitive bad => cases bad

end JsProof.Test262.TemporalOffsetTypes

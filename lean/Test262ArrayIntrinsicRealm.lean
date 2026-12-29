import Test262ArrayIntrinsicSyntax
import ObjectIteratorIndexedData
import ObjectDelete

/-!
Resolve Array.prototype.toString and its call method in the projected
realm. The intrinsic object stringifier survives deletion of the public
property. Lexical names and Script var bindings are reserved up front.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayIntrinsic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open Conversion (valueOfKey toStringKey)
open ArrayJoin (joinKey)

open ObjectTag (World Native)
open Tagging (tagKey)
open ObjectBox (Brand)

open ObjectTag (allocate record link shape ordinary lookup callback call)
open Iteration

def method := ObjectTag.initial.nodes.length
def join := method + 1
def callFn := method + 2
def objectProto := Brand.ordinary.prototype
def arrayProto := Brand.array.prototype
def fnProto := Brand.function.prototype

def boot : World :=
  let t := (allocate ObjectTag.initial (ObjectBox.functionObject 0) .action).2
  let t := (allocate t (ObjectBox.functionObject 1) .action).2
  let t := (allocate t (ObjectBox.functionObject 1) .action).2
  let a := (ObjectTag.decorate arrayProto (ObjectBox.prototype .array)).put
    toStringKey (ObjectTag.methodLink method)
  let fn := (ObjectTag.decorate fnProto (ObjectBox.prototype .function)).put
    (key "call") (ObjectTag.methodLink callFn)
  (t.setNode arrayProto (a.put joinKey (ObjectTag.methodLink join))).setNode fnProto fn

def reserve : Option World := do
  let t ← ObjectTag.reserve boot false "proxyObj"
  let t ← ObjectTag.reserve t false "proxy"
  let t ← ObjectTag.reserve t false "revoke"
  let t ← ObjectTag.reserve t true "revokeOnGet"
  ObjectTag.reserve t true "proxyTarget"

def start : Option World := do
  let h ← reserve
  guard (decide (Indexed.read h objectProto toStringKey = some (.object ObjectTag.stringMethod)))
  let (.normal true,t) ← Deletion.remove h objectProto toStringKey | none
  guard (decide (Indexed.read t objectProto toStringKey = some .undef))
  return t

def Reads (h : World) (i : Nat) (k : Key) (v : V) :=
  Get call h i k (.object i) h.nodes.length (.normal v,h)

def Started (t : World) :=
  ∃ h, reserve = some h ∧ Reads h objectProto toStringKey (.object ObjectTag.stringMethod) ∧
    Deletion.Removed h objectProto toStringKey (.normal true,t) ∧ Reads t objectProto toStringKey .undef

theorem started {t : World} (ok : start = some t) : Started t := by
  obtain ⟨h,e,ok⟩ := unpack ok
  obtain ⟨_,present,ok⟩ := unpack ok
  obtain ⟨⟨r,u⟩,removed,ok⟩ := unpack ok
  cases r with
  | normal b =>
    cases b with
    | true =>
      obtain ⟨_,absent,last⟩ := unpack ok
      cases last
      exact ⟨h,e,Indexed.get_data (of_decide_eq_true (guarded present)) _,
        Deletion.remove_iff.mp removed,Indexed.get_data (of_decide_eq_true (guarded absent)) _⟩
    | false => cases ok
  | _ => cases ok

def resolve (h : World) :=
  decide (Indexed.read h arrayProto toStringKey = some (.object method)) &&
  decide (Indexed.read h method (key "call") = some (.object callFn)) &&
  decide (Indexed.read h objectProto toStringKey = some .undef)

theorem resolved {h : World} (ok : resolve h = true) :
    Reads h arrayProto toStringKey (.object method) ∧
    Reads h method (key "call") (.object callFn) ∧
    Reads h objectProto toStringKey .undef := by
  rw [resolve,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨Indexed.get_data (of_decide_eq_true ok.1.1) _,
    Indexed.get_data (of_decide_eq_true ok.1.2) _,Indexed.get_data (of_decide_eq_true ok.2) _⟩
end JsProof.Test262.ArrayIntrinsic

import ObjectStringSplitConversion
import Test262StringEditionReadV
import Test262StringCallArgument

/-! Ordinary inherited and borrowed calls of String.prototype.split.
The heap projects out unobserved intrinsic keys. Receiver inputs are
closed values. No RegExp subclass, species override or flags are admitted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringSplit
open Objects
open Strings.Protocol (Input)
open Values (Datum Text)
open PrimitiveHome (key)
open StringScripts (State World proto getter)
open BoxedBrand (link)

def splitKey := key "split"
def symbolKey := Key.symbol (StringEdition.symbol .split)
def splitFn := Objects.Value.object 23
def arrayFn := Objects.Value.object 24
def regexpFn := Objects.Value.object 26
def charFn := Objects.Value.object 27

def initial : World :=
  let h := StringScripts.initial.setNode 13 (StringScripts.boxPrototype 13
    [(splitKey,link 23),(key "charAt",link 27)])
  let t := h.setNode 1 (proto 0 [(Conversion.toStringKey,link 4),(key "constructor",link 24)])
  {t with nodes := t.nodes ++ [{},{},proto 0 [(symbolKey,link 26)],{},{}]}

inductive Target where
  | direct | self | numberPrototype
  deriving Repr, Lean.ToExpr, DecidableEq

def copy (h : World) (i : ObjectId) : Option World := do
  let (.normal v,t) ← StringScripts.lookup h 13 splitKey | none
  if v = splitFn then
    let (.normal true,u) ← Objects.set getter t i splitKey v (.object i) 3 | none
    return u
  else none

def Copied (h : World) (i : ObjectId) (t : World) :=
  ∃ u, Get getter h 13 splitKey (.object 13) 3 (.normal splitFn,u) ∧
    Objects.Set getter u i splitKey splitFn (.object i) 3 (.normal true,t)

theorem copied (ok : copy h i = some t) : Copied h i t := by
  obtain ⟨result,read,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next v u =>
    split at rest
    next yes =>
      subst v
      obtain ⟨out,write,finish⟩ := Assign.bind_some_iff.mp rest
      split at finish
      next => cases finish;exact ⟨u,StringScripts.lookup_iff.mp read,set_iff.mpr write⟩
      next => cases finish
    next => cases rest
  next => cases rest

def borrow (h : World) (r : Objects.Value) : Target → Option World
  | .direct => some h
  | .self => match r with | .object i => copy h i | _ => none
  | .numberPrototype => copy h 10

inductive Borrow (h : World) : Objects.Value → Target → World → Prop where
  | direct : Borrow h v .direct h
  | self : Copied h i t → Borrow h (.object i) .self t
  | number : Copied h 10 t → Borrow h v .numberPrototype t

theorem borrowed (ok : borrow h r dest = some t) : Borrow h r dest t := by
  cases dest with
  | direct => cases ok;exact .direct
  | numberPrototype => exact .number (copied ok)
  | self =>
    cases r with
    | object => exact .self (copied ok)
    | _ => cases ok

def lookup (h : World) (r : Objects.Value) (k : Key) : Option (Outcome State Objects.Value) := do
  let i ← match r with
    | .object i => some i
    | _ => StringScripts.wrapperPrototype r
  Objects.get getter h i k r 3

inductive Lookup (h : World) (k : Key) (v : Objects.Value) : Objects.Value → World → Prop where
  | object : Get getter h i k (.object i) 3 (.normal v,t) → Lookup h k v (.object i) t
  | primitive : StringScripts.wrapperPrototype r = some i →
      Get getter h i k r 3 (.normal v,t) → Lookup h k v r t

theorem looked (ok : lookup h r k = some (.normal v,t)) : Lookup h k v r t := by
  cases r with
  | object => exact .object (get_iff.mpr ok)
  | symbol => exact .primitive (i:=19) rfl (get_iff.mpr ok)
  | primitive =>
    obtain ⟨i,hit,read⟩ := Assign.bind_some_iff.mp ok
    exact .primitive hit (get_iff.mpr read)

end JsProof.Test262.StringSplit

import Test262JSONAmbient
import Test262JSONInspection
import ObjectArrayWrite

/-! Install a single fresh data property in a projected pristine realm.
Object.prototype has no inherited methods. Array.prototype is an
actual empty array, so a new indexed element extends its own length. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONInherited
open Objects
open Values (Text)
open GeneratorMeta (V Store)
open JSONReviver (noGetters)

inductive Site where
  | obj (name : String)
  | arr (index : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def Site.id : Site → ObjectId
  | .obj _ => 0
  | .arr _ => 1

def Site.text : Site → Text
  | .obj name => (bytes name).map Char.toNat
  | .arr i => Reviver.index i

def Site.key (loc : Site) := Key.string loc.text

def Site.safe : Site → Bool
  | .obj name =>
    BoundInvocation.identifier name &&
      !["constructor","hasOwnProperty","isPrototypeOf","propertyIsEnumerable",
        "toLocaleString","toString","valueOf","__proto__","__defineGetter__",
        "__defineSetter__","__lookupGetter__","__lookupSetter__"].contains name
  | .arr j => decide (j < 4096)

def protoArray : Object := Arrays.withLength {prototype := some 0} 0 true

def pristine : Store := ⟨[{},protoArray],()⟩

def install (loc : Site) (v : V) : Option Store := do
  guard loc.safe
  match loc with
  | .obj _ =>
    let (.normal true,t) ← Objects.set noGetters pristine 0 loc.key v (.object 0) 2 | none
    return t
  | .arr j =>
    guard (decide (loc.key.arrayIndex = some j))
    let (true,o) := Arrays.writeElement protoArray 0 true loc.key v | none
    return pristine.setNode 1 o

inductive Installed (v : V) : Site → Store → Prop where
  | object (safe : (Site.obj name).safe = true)
      (write : Objects.Set noGetters pristine 0 (Site.obj name).key v (.object 0) 2
        (.normal true,h)) : Installed v (.obj name) h
  | array (safe : (Site.arr j).safe = true) (key : (Site.arr j).key.arrayIndex = some j)
      (write : Arrays.writeElement protoArray 0 true (Site.arr j).key v = (true,o))
      (size : Arrays.lengthOf o = some (j+1,true)) :
      Installed v (.arr j) (pristine.setNode 1 o)

theorem installed {loc v h} (ok : install loc v = some h) : Installed v loc h := by
  unfold install at ok
  obtain ⟨_,safe,rest⟩ := Assign.bind_some_iff.mp ok
  have yes := ModuleJSON.acceptedGuard safe
  cases loc with
  | obj name =>
    obtain ⟨⟨out,t⟩,write,done⟩ := Assign.bind_some_iff.mp rest
    cases out with
    | normal b =>
      cases b <;> cases done
      exact .object yes (Objects.set_iff.mpr write)
    | typeError | throwValue => cases done
  | arr j =>
    obtain ⟨_,idx,done⟩ := Assign.bind_some_iff.mp rest
    have key : (Site.arr j).key.arrayIndex = some j :=
      of_decide_eq_true (ModuleJSON.acceptedGuard idx)
    cases step : Arrays.writeElement protoArray 0 true (Site.arr j).key v with
    | mk b o =>
      rw [step] at done
      cases b <;> cases done
      refine .array yes key step ?_
      have size := Arrays.write_length (Arrays.index_ne_length key)
        (Arrays.length_read {prototype := some 0} true (Nat.zero_le Arrays.maxLength)) step
      rw [Arrays.eligible_iff.mpr ⟨j,key,Nat.zero_le j⟩,key] at size
      exact size

theorem inherited_read {S} {s : Heap S} {i key child j parent value}
    (own : s.node i = some child) (gone : child.own key = none)
    (proto : child.prototype = some j) (base : s.node j = some parent)
    (slot : parent.own key = some (.fresh value)) (call : Calls S) :
    Get call s i key (.object i) 2 (.normal value,s) :=
  ⟨_,.parent own gone proto (.own base slot),.data⟩

end JsProof.Test262.JSONInherited

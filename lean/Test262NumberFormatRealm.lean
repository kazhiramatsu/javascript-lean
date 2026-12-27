import Test262NumberFormatGate
import Test262ClassBoxed
import Test262NumericTextRules

/-!
Pristine intrinsics used by the decimal method profile. The method
lookup and the NumberData check are separate operations. In particular
Function.prototype.call can invoke a Number method with an invalid receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NumberFormat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State Brand put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)

def Method.label : Method → String
  | .toFixed => "toFixed"
  | .toPrecision => "toPrecision"
  | .toExponential => "toExponential"
  | .toString => "toString"

def start := ObjectBox.initial.nodes.length

def Method.id : Method → ObjectId
  | .toFixed => start
  | .toPrecision => start + 1
  | .toExponential => start + 2
  | .toString => start + 3

def callId := start+4
def baseText := start+5
def arrayText := start+6
def joinId := start+7
def functionText := start+8
def failId := start+9
def countId := start+10
def testError := start+11

def link (o : Object) (name : String) (id : ObjectId) :=
  o.put (key name) (.data (.object id) true false true)

def install (o : Object) (m : Method) := link o m.label m.id

def realm : World :=
  let number := [Method.toFixed,.toPrecision,.toExponential,.toString].foldl
    install (ObjectBox.prototype .number)
  let obj := link (ObjectBox.prototype .ordinary) "toString" baseText
  let array := link (link (ObjectBox.prototype .array) "toString" arrayText) "join" joinId
  let fn := link (link (ObjectBox.prototype .function) "toString" functionText) "call" callId
  let arities := [1,1,1,1,1,0,0,1,0,0,0]
  let h : World := ⟨ObjectBox.initial.nodes ++ arities.map ObjectBox.functionObject ++ [{prototype := some Brand.ordinary.prototype}],{}⟩
  (((h.setNode Brand.number.prototype number).setNode Brand.ordinary.prototype obj).setNode
    Brand.array.prototype array).setNode Brand.function.prototype fn

def validReceiver (h : World) : V → Option Number
  | .primitive (.number n) => some n
  | .object i => match ObjectBox.internal h i with
    | some (.primitive (.number n)) => some n
    | _ => none
  | _ => none

def ThisNumber (h : World) (v : V) (x : Number) : Prop :=
  v = .primitive (.number x) ∨
    ∃ i, v = .object i ∧ ObjectBox.internal h i = some (.primitive (.number x))

def direct (h : World) (m : Method) (i : ObjectId) : Option Unit := do
  let v ← ObjectBox.read h i (key m.label)
  guard (decide (v = .object m.id))

def alias (h : World) (m : Method) : Option Unit := do
  let fn ← ObjectBox.lookup h m.label
  guard (decide (fn = .object m.id))

def checkCall (h : World) (m : Method) : Option Unit := do
  let fn ← ObjectBox.read h m.id (key "call")
  guard (decide (fn = .object callId))

variable {h : World} {id : ObjectId} {m : Method} {v : V} {x : Number}

theorem receiver_iff : validReceiver h v = some x ↔ ThisNumber h v x := by
  constructor
  · intro ok
    cases v with
    | object i =>
      rw [validReceiver] at ok
      split at ok
      next data => cases ok;exact .inr ⟨i,rfl,data⟩
      cases ok
    | primitive d => cases d <;> cases ok;exact .inl rfl
    | _ => cases ok
  · rintro (rfl|⟨_,rfl,data⟩)
    · rfl
    rw [validReceiver,data]

theorem direct_iff : direct h m id = some () ↔
    ClassBoxed.Data h id (key m.label) (.object m.id) := by
  constructor
  · intro ok
    obtain ⟨_,read,equal⟩ := unpack ok
    rw [of_decide_eq_true (guarded equal)] at read
    exact ClassBoxed.data_iff.mp read
  · intro ok
    exact repack ok.1 (by rw [decide_eq_true rfl];rfl)

theorem call_iff : checkCall h m = some () ↔
    ClassBoxed.Data h m.id (key "call") (.object callId) := by
  constructor
  · intro ok
    obtain ⟨_,read,equal⟩ := unpack ok
    rw [of_decide_eq_true (guarded equal)] at read
    exact ClassBoxed.data_iff.mp read
  · intro ok
    exact repack ok.1 (by rw [decide_eq_true rfl];rfl)

theorem alias_iff : alias h m = some () ↔ ObjectBox.lookup h m.label = some (.object m.id) := by
  constructor
  · intro ok
    obtain ⟨_,found,equal⟩ := unpack ok
    rw [of_decide_eq_true (guarded equal)] at found
    exact found
  · intro found
    exact repack found (by rw [decide_eq_true rfl];rfl)

theorem intrinsic (m : Method) :
    direct realm m Brand.number.prototype = some () ∧ checkCall realm m = some () ∧
      ObjectBox.own realm m.id (key "length") = some (num 1) := by
  cases m <;> exact ⟨rfl,rfl,rfl⟩

theorem proto_zero : validReceiver realm (.object Brand.number.prototype) = some .posZero := rfl
end JsProof.Test262.NumberFormat

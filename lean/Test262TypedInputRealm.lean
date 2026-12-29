import Test262TypedInputRead
import ObjectStringConversion

/-!
Ordinary properties, generator flow, Symbol length conversion and object
identity of thrown Test262Error instances. Both generator resumptions
use the same receiver. No element conversion callback is available.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInput
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorProto.Read (ending)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Static (Frame Phase End)
open TypedArrays.ObjectInput (Constructs evaluate)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assign (lengthKey)
open TypedStaticGate (State Event Memory iteratorKey ordinary errorObject emit exception
  unsupported fresh thrown Threw)

open TypedStaticGate.Id (typed customProto src iter getter record openIt next)
open GeneratorControl (Flow Trace drive Request)

def request : TypedArrays.ObjectInput.Request := ⟨typed,src,Symbols.Constant.iterator.id⟩

def ctor := TypedStaticGate.concrete.put ConstructorRealm.protoKey
  (.data (.object customProto) false false false)

def world (x : Object) : Memory :=
  let h := (TypedStaticGate.initial .empty).setNode typed ctor
  (h.setNode src x).setNode iter
    ((ordinary.put iteratorKey (.data (.object openIt) true false true)).put nextKey
      (.data (.object next) true false true))

def initial (s : Source) : Memory := world <| match s with
  | .getter => TypedStaticGate.source .getIter
  | .size => TypedStaticGate.source .length
  | .symbol => ordinary.put lengthKey (.fresh (.symbol (Symbols.Constant.iterator.id+1)))
  | .invalid => ordinary
  | .iterator => {prototype:=some iter}

def stage : Flow Unit := .perform () fun err => .stop (.thrown err)

def program := (Flow.yieldValue (num 0)).followedBy stage
def again : Request := ⟨.next,.undef⟩

def makeError : GeneratorControl.Host Unit Memory := fun h _ =>
  let (id,t) := h.allocate errorObject
  some (.object id,{t with extra:={t.extra with error:=some id}})

theorem generator (h : Memory) :
    ∃ k, Trace makeError program h ⟨.suspended (num 0) k,h,[]⟩ ∧ k again = stage ∧
    ∀ t : Memory, ∃ e u, Trace makeError (k again) t ⟨.stopped (.thrown e),u,[((),e)]⟩ ∧
      u.extra.error = some t.nodes.length ∧ e = .object t.nodes.length ∧
      u.node t.nodes.length = some errorObject := by
  refine ⟨_,.pause,rfl,fun t => ?_⟩
  let u := (t.allocate errorObject).2
  let v : Memory := {u with extra:={u.extra with error:=some t.nodes.length}}
  exact ⟨_,v,GeneratorControl.drive_sound rfl,rfl,rfl,t.node_allocate errorObject⟩

def drivePart (body : Flow Unit) (h : Memory) : Outcome State V :=
  match drive makeError body (emit h .advance) with
  | some ⟨.suspended v _,t,_⟩ =>
    fresh t ((ordinary.put valueKey (.fresh v)).put doneKey (.fresh (flag false)))
  | some ⟨.stopped (.thrown err),t,_⟩ => (.throwValue err,t)
  | _ => unsupported h

def call (s : Source) : Calls State := fun fn self args h =>
  if self ≠ .object src ∨ args ≠ [] then unsupported h
  else match s with
  | .iterator =>
    if fn = openIt ∧ h.extra.log = [] then (.normal self,emit h .openIt)
    else if fn = next ∧ h.extra.log = [.openIt] then drivePart program h
    else if fn = next ∧ h.extra.log = [.openIt,.advance] then drivePart stage h
    else unsupported h
  | .getter | .size =>
    if fn = getter then exception (emit h (if s = .getter then .getIterator else .size))
    else unsupported h
  | _ => unsupported h

def length (s : Source) (h : Memory) (id : ObjectId) : Option (Outcome State Nat) := do
  let got ← get (call s) h id lengthKey (.object id) h.nodes.length
  got.bind fun x t => do
    let raw ← (Strings.Codec.mk (fun _ => none) (fun _ => none) (fun _ => none)).asNumber x
    return (raw.map fun n => ArraySearch.toLength (ArraySearch.truncate n),t)

def ops (s : Source) : TypedArrays.ObjectInput.Ops State where
  hooks := ⟨call s,TypedStaticGate.callable⟩
  length := length s
  put := fun _ _ _ _ => none
  attach := fun _ _ => none

def Write.value : Write → Option V
  | .none => Option.none
  | .object => some (.object record)
  | .boolean => some (flag true)
  | .number => some (num 42)

def update (s : Source) (h : Memory) (w : Write) : Option Memory := do
  let some v := w.value | return h
  let (.normal true,t) ← Objects.set (call s) h src iteratorKey v (.object src) h.nodes.length | none
  return t

def Updated (s : Source) (h : Memory) (w : Write) (t : Memory) : Prop :=
  match w.value with
  | none => h = t
  | some v => Objects.Set (call s) h src iteratorKey v (.object src) h.nodes.length (.normal true,t)

theorem updated {s : Source} {h t : Memory} {w : Write} (ok : update s h w = some t) :
    Updated s h w t := by
  rw [update] at ok
  rw [Updated]
  cases action : w.value <;> rw [action] at ok
  · exact Option.some.inj ok
  · obtain ⟨⟨result,u⟩,step,answer⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | normal b =>
      cases b
      · cases answer
      · cases answer;exact set_iff.mpr step
    | _ => cases answer
end JsProof.Test262.TypedInput

import Test262ArrayCoercionSyntax
import ObjectArrayJoinDispatch
import ObjectIteratorIndexedData
import ObjectArrayCreate
import ObjectTag
import ObjectStringConversion

/-!
The root environment holds distinct Object and Array prototypes, method
identities and error prototypes. Objects, restated methods and throwing
constructors allocate separate identities. No source-visible reference to
a prior stateless converter survives replacement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCoercion
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish)
open Assignments (ascii)
open Assign (lengthKey indexKey)
open Iteration
open Conversion (valueOfKey toStringKey)
open ArrayJoin (joinKey)

def src := 0
def objectProto := 1
def arrayProto := 2
def intrinsicValue := 3
def intrinsicText := 4
def joinFn := 5
def arrayText := 6
def typeProto := 11
def harnessProto := 12

def Op.id : Op → Nat
  | .join => joinFn
  | .ends .pop => 7
  | .ends .push => 8
  | .ends .shift => 9
  | .ends .unshift => 10

def ordinary : Object := {prototype := some objectProto}

def prototype : Object :=
  {properties := [
    (valueOfKey,.data (.object intrinsicValue) true false true),
    (toStringKey,.data (.object intrinsicText) true false true)]}

def array : Object :=
  let a := (Arrays.build (some objectProto) 0 []).put toStringKey (.data (.object arrayText) true false true)
  ([.join,.ends .pop,.ends .push,.ends .shift,.ends .unshift] : List Op).foldl
    (fun v m => v.put (key m.name) (.data (.object m.id) true false true)) a

structure Focus where
  id : Nat
  value : Option (Nat × Body)
  string : Option (Nat × Body)
  deriving Repr, Lean.ToExpr

structure Book where
  active : Focus := ⟨src,none,none⟩
  log : List Conversion.Hint := []
  deriving Repr, Lean.ToExpr

abbrev Memory := Heap Book
abbrev Reply := Outcome Book V

def initial : Memory :=
  { nodes := [ordinary,prototype,array,{},{},{},{},{},{},{},{},
      ordinary,ordinary],extra := {} }

def inert : Calls Book := fun _ _ _ h => (.typeError,h)

def set (h : Memory) (i : Nat) (k : Key) (v : V) : Option Memory := do
  let (.normal true,t) ← Objects.set inert h i k v (.object i) h.nodes.length | none
  return t

theorem set_rule {h t : Memory} {i : Nat} {k : Key} {v : V} (ok : set h i k v = some t) :
    Set inert h i k v (.object i) h.nodes.length (.normal true,t) := by
  obtain ⟨⟨out,u⟩,done,e⟩ := unpack ok
  cases out with
  | normal v => cases v <;> cases e; exact set_iff.mpr done
  | _ => cases e

def arrayObject (vs : List V) := Arrays.construct (some arrayProto) vs

def start : Mode → Option Memory
  | .borrowed m => do
    let v ← Indexed.read initial arrayProto (key m.name)
    guard (decide (v = .object m.id))
    set initial src (key m.name) v
  | .separator xs => do
    let o ← arrayObject (xs.map num)
    return initial.setNode src o
  | .items => some initial

inductive Started : Mode → Memory → Prop where
  | borrowed : Get inert initial arrayProto (key m.name) (.object arrayProto) initial.nodes.length
        (.normal (.object m.id),initial) →
      Set inert initial src (key m.name) (.object m.id) (.object src) initial.nodes.length
        (.normal true,t) → Started (.borrowed m) t
  | sequence : Arrays.Constructs (some arrayProto) (xs.map num) (some o) →
      Started (.separator xs) (initial.setNode src o)
  | items : Started .items initial

theorem started {m : Mode} {t : Memory} (ok : start m = some t) : Started m t := by
  cases m with
  | borrowed =>
    obtain ⟨v,got,rest⟩ := unpack ok
    obtain ⟨_,good,done⟩ := unpack rest
    cases of_decide_eq_true (guarded good)
    exact .borrowed (Indexed.get_data got _) (set_rule done)
  | separator =>
    obtain ⟨_,built,e⟩ := unpack ok
    cases e
    exact .sequence (Arrays.construct_iff.mp built)
  | items => cases ok;exact .items

def addMethod (h : Memory) (o : Object) (k : Key) : Option Body →
    Option (Nat × Body) × Object × Memory
  | none => (none,o,h)
  | some f =>
    let (i,t) := h.allocate ordinary
    (some (i,f),o.put k (.fresh (.object i)),t)

def make (h : Memory) (m : Methods) : Nat × Memory :=
  let (value,a,h) := addMethod h ordinary valueOfKey m.value
  let (string,o,h) := addMethod h a toStringKey m.string
  let (i,t) := h.allocate o
  (i,{t with extra := ⟨⟨i,value,string⟩,[]⟩})

theorem active (h : Memory) (m : Methods) : (make h m).2.extra.active.id = (make h m).1 := rfl

def typeError (h : Memory) := h.allocate {prototype := some typeProto}
def sentinel (h : Memory) :=
  h.allocate {prototype := some harnessProto,properties := [(key "message",.fresh (str ""))]}

def body (h : Memory) : Body → Reply
  | .give d => (.normal (.primitive d),h)
  | .fresh =>
    let (i,t) := h.allocate ordinary
    (.normal (.object i),t)
  | .raise s => (.throwValue (.primitive (.text s)),h)
  | .sentinel =>
    let (i,t) := sentinel h
    (.throwValue (.object i),t)
end JsProof.Test262.ArrayCoercion

import Test262StringCast
import Test262StringFlagsRealm

/-! A null symbol hook on an unbranded object. Allocate the object
first, then assign the symbol and replace its inherited conversion
methods by ordinary assignment. A separate function object is added
only for the callable replace/replaceAll variants. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringNullHook
open Objects
open Values (Text)
open StringScripts (World proto getter)
open StringCast (Registry)
open Strings.Protocol (Hook)

def search : ObjectId := 36
def exec : ObjectId := 37
def target : ObjectId := 38
def convert : ObjectId := 39
def fail : ObjectId := 40
def callback : ObjectId := 41
def pattern := Objects.Value.object target
def text (s : Text) := Objects.Value.primitive (.text s)
def key (m : Hook) := Key.symbol (StringEdition.symbol m)

def execKey := Key.string (Assignments.ascii "exec")
def origin :=
  (StringFlags.origin.put (key .search) (BoxedBrand.link search)).put execKey (BoxedBrand.link exec)

def initial :=
  let h := StringFlags.initial.heap.setNode StringFlags.prototype origin
  { h with nodes := h.nodes ++ List.replicate 2 (Object.mk none true []) }

theorem inherited :
    initial.node StringFlags.prototype = some origin ∧
    origin.own (key .matching) = some (.data (.object StringFlags.matcher) true false true) ∧
    origin.own (key .search) = some (.data (.object search) true false true) ∧
    origin.own execKey = some (.data (.object exec) true false true) :=
  ⟨rfl,rfl,rfl,rfl⟩

def created := (initial.allocate (proto 0)).2
def start (m : Hook) := (proto 0).put (key m) (.fresh (.primitive .null))
def assigned (m : Hook) := created.setNode target (start m)
def stringMethod (m : Hook) := (start m).put Conversion.toStringKey (.fresh (.object convert))
def first (m : Hook) := ((assigned m).allocate {}).2.setNode target (stringMethod m)
def object (m : Hook) := (stringMethod m).put Conversion.valueOfKey (.fresh (.object fail))
def second (m : Hook) := ((first m).allocate {}).2.setNode target (object m)

def heap (m : Hook) : Option Text → World
  | none => second m
  | some _ => ((second m).allocate {}).2

def registry (s : Text) (extra : Option Text) : Registry :=
  let fs := [(fail,StringCast.Method.mk none .error),(convert,⟨none,.value (.text s)⟩)]
  match extra with
  | some t => (callback,⟨none,.value (.text t)⟩) :: fs
  | none => fs

def ops (s : Text) (extra : Option Text) := StringCast.ops (registry s extra)

structure Installed (m : Hook) : Prop where
  created : initial.node target = none ∧ StringNullHook.created.node target = some (proto 0)
  null : Objects.Set getter StringNullHook.created target (key m) (.primitive .null) pattern 3
    (.normal true,assigned m)
  toString : Objects.Set getter ((assigned m).allocate {}).2 target Conversion.toStringKey
    (.object convert) pattern 3 (.normal true,first m)
  valueOf : Objects.Set getter ((first m).allocate {}).2 target Conversion.valueOfKey
    (.object fail) pattern 3 (.normal true,second m)
  fresh : (assigned m).node convert = none ∧ (first m).node fail = none ∧
    (second m).node callback = none

theorem installed (m : Hook) : Installed m := by
  cases m <;> exact ⟨⟨rfl,rfl⟩,set_iff.mpr rfl,set_iff.mpr rfl,set_iff.mpr rfl,rfl,rfl,rfl⟩

theorem own (m : Hook) (extra : Option Text) :
    (heap m extra).node target = some (object m) ∧
    (object m).own (key m) = some (.fresh (.primitive .null)) ∧
    (object m).own Conversion.toStringKey = some (.fresh (.object convert)) ∧
    (object m).own Conversion.valueOfKey = some (.fresh (.object fail)) := by
  cases m <;> cases extra <;> exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.StringNullHook

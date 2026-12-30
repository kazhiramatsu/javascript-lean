import ObjectIntlOptions
import ObjectIntlLocaleList
import ObjectDefineProperties
import ObjectIsArray

/-!
The ordinary prototypes and own slots used by FilterLocales.
DefineProperties installs the localeMatcher accessor on Object.prototype
from a one-property descriptor bag. The wrapper prototypes are separate
ordinary objects that each inherit the installed property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Filter
open Options (field ascii)

inductive Mode where
  | plain | poisoned | counted
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Primitive where
  | truth | string | seven | symbol
  deriving Repr, Lean.ToExpr, DecidableEq

def Primitive.value (sym : SymbolId) : Primitive → Value
  | .truth => .primitive (.flag true)
  | .string => .primitive (.text (ascii "test"))
  | .seven => .primitive (.number (.ofNat 7))
  | .symbol => .symbol sym

structure State where
  slot : Option (ObjectId × Value) := none
  getters : List Value := []
  deriving Repr, DecidableEq

abbrev Memory := Heap State

def matcher := field "localeMatcher"
def best : Value := .primitive (.text (ascii "best fit"))
def record : Object := {prototype:=some 0}
def array := ArrayCallback.Dense.buffer (some 5) []
def fn : ObjectId := 6
def descriptor := record.put (field "get") (.fresh (.object fn))
def properties := record.put matcher (.fresh (.object 7))
def installed := Descriptor.accessor (some fn) none false false

def before : Memory := ⟨[{},record,record,record,record,record,{},descriptor,properties,array],{}⟩
def after := before.setNode 0 (({} : Object).put matcher installed)
def start : Mode → Memory
  | .plain => before
  | _ => after

def hooks : Properties.Hooks State := ⟨fun _ _ _ h => (.typeError,h),fun _ i => decide (i = fn)⟩

theorem defined : Properties.DefinesMany hooks before 3 0 8 (.normal (.object 0),after) :=
  Properties.defineProperties_iff.mp (by rfl)

theorem attributes : (after.node 0).bind (fun o => o.own matcher) = some installed := by rfl

def prototypes : Value → Option ObjectId
  | .primitive (.flag _) => some 1
  | .primitive (.text _) => some 2
  | .primitive (.number _) => some 3
  | .symbol _ => some 4
  | _ => none

def remember (s : State) (id : ObjectId) (v : Value) : State := {s with slot:=some (id,v)}
def log (h : Memory) (v : Value) := {h with extra:={h.extra with getters:=h.extra.getters ++ [v]}}

def calls (mode : Mode) : Calls State := fun i receiver args h =>
  if i = fn ∧ args = [] then
    let t := log h receiver
    match mode with
    | .counted => (.normal best,t)
    | .poisoned => (.throwValue (.object t.nodes.length),(t.allocate {}).2)
    | .plain => (.typeError,t)
  else (.typeError,h)

def ops (mode : Mode) : ArraySearch.Ops State :=
  { ArrayCallback.Dense.base (calls mode) with box:=Assign.freshBox prototypes remember }

theorem harmful (h : Memory) (receiver : Value) :
    calls .poisoned fn receiver [] h =
      (.throwValue (.object (log h receiver).nodes.length),((log h receiver).allocate {}).2) :=
  rfl

end JsProof.Objects.Intl.Filter

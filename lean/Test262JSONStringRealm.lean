import ObjectJSONSetupLaws
import Test262JSONWriteHeap

/-! An initialized serialization realm for literals. Function objects
have empty bodies. Data wrappers retain their internal primitive.
Prototype methods are unmodified. Unsupported inherited reads through
a replacer list cannot be mistaken for absent properties. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONStringRealm
open Objects
open Values (Datum Text)
open GeneratorMeta (Store V ascii)
open Reviver (Action)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

structure Facts where
  wrappers : List (ObjectId × Datum) := []
  functions : List ObjectId := []
  symbols : Nat := 0
  locals : List (String × V) := []
  deriving Repr

abbrev State := Heap Facts
def initial : State := JSONReviver.initial ModuleJSON.Data.initial {}

def captured (s : State) : Store := ⟨s.nodes,()⟩

def localValue (s : State) (key : String) : Option V :=
  (s.extra.locals.find? (fun p => p.1 == key)).map Prod.snd

def lookupBox (i : ObjectId) : List (ObjectId × Datum) → Option Datum
  | [] => none
  | (j,d)::tail => if i = j then some d else lookupBox i tail

def wrapped (s : State) (i : ObjectId) : Option Datum := lookupBox i s.extra.wrappers

def callable (s : State) (i : ObjectId) := s.extra.functions.any (fun f => decide (i = f))

def inherited (name : Text) : Bool :=
  ["__proto__","constructor","toString","toLocaleString","hasOwnProperty","valueOf",
   "propertyIsEnumerable","isPrototypeOf","__defineGetter__","__defineSetter__",
   "__lookupGetter__","__lookupSetter__"].any fun key => decide (ascii key = name)

def read (s : State) : V → Text → Option (Outcome Facts V)
  | .object i,k => do
    if inherited k then
      let o ← s.node i
      guard ((o.own (.string k)).isSome)
    JSONWriteHeap.read s (.object i) k
  | v,k => JSONWriteHeap.read s v k

theorem getter {s i k out} (ok : read s (.object i) k = some out) :
    Get JSONReviver.noGetters s i (.string k) (.object i) s.nodes.length out := by
  rw [read] at ok
  cases flag : inherited k with
  | false => rw [flag] at ok; exact get_iff.mpr ok
  | true =>
    rw [flag] at ok
    obtain ⟨_,_,rest⟩ := bind_some_iff.mp ok
    obtain ⟨_,_,done⟩ := bind_some_iff.mp rest
    exact get_iff.mpr done

def emptyCall (s : State) (i : ObjectId) (_ : V) (_ : List V) : Action Facts V :=
  if callable s i then some (.normal .undef,s) else none

def unbox (s : State) (i : ObjectId) : Action Facts JSONWrite.Prepared :=
  match wrapped s i with
  | none => some (.normal (.value (.object i)),s)
  | some d => some (.normal (.value (.primitive d)),s)

def key (s : State) (i : ObjectId) : Action Facts (Option Text) :=
  match wrapped s i with
  | some (.number n) => (NumberText.render n).map fun k => (.normal (some k),s)
  | some (.text k) => some (.normal (some k),s)
  | _ => some (.normal none,s)

def width (s : State) (i : ObjectId) : Action Facts V :=
  match wrapped s i with
  | some (.number n) => some (.normal (.primitive (.number n)),s)
  | some (.text text) => some (.normal (.primitive (.text text)),s)
  | _ => some (.normal (.object i),s)

def writer (s : State) : JSONWrite.Ops Facts :=
  { JSONWriteHeap.world (captured s) with
    getV := read, callable := callable s, call := emptyCall, unbox := unbox }

def ops (s : State) : JSONSetup.Ops Facts := ⟨writer s,key,width⟩

theorem primitive_key {s i n} (slot : wrapped s i = some (.number n)) {text}
    (ok : key s i = some (.normal (some text),s)) :
    NumberText.spelling n = text ∧ NumericText.toNumber text = some (NumberText.canonical n) := by
  rw [key,slot] at ok
  dsimp only at ok
  cases encoded : NumberText.render n with
  | none => rw [encoded] at ok; cases ok
  | some name =>
    rw [encoded] at ok
    cases ok
    exact NumberText.render_iff.mp encoded

theorem spacing {s i n} (slot : wrapped s i = some (.number n)) :
    JSONSetup.width (ops s) s (.object i) = some (.normal (List.replicate (JSONSetup.spaces n) 32),s) := by
  rw [JSONSetup.width]
  change Reviver.thenDo (width s i) _ = _
  rw [width,slot]
  rfl

end JsProof.Test262.JSONStringRealm

import Test262TypedInputHooksRead
import Test262TypedCtorProtoRun

/-!
The helper can return an array, an array-like record, or a wrapper
whose @@iterator opens the original two-element dense list. Buffer
factories attempt the dense construction inside the helper first.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputHooks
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
open TypedArrays.ObjectInput (Constructs evaluate Compatible)
open Assign (lengthKey indexKey)
open TypedStaticGate (iteratorKey ordinary errorObject)
open TypedStaticGate.Id (typed customProto src iter getter record openIt next)
open TypedInput (request)
open ByteConversions (Column)
open TypedStaticStore (Committed commit)
open TypedColumn (normalize lane)
open TypedInputCells (State Memory Event Place Stored Raised raised compatible ops base emit
  exception unsupported member caught stored)
open TypedStaticGate.Id (arrayProto valueOf method list)
open Iteration.Indexed (Cursor)
open ArraySearch (limit)

inductive Shape where
  | array | like | iterable
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Stage where
  | caller | helper
  deriving Repr, Lean.ToExpr, DecidableEq

def route : Factory → Shape × Stage
  | .passthrough | .array => (.array,.caller)
  | .arrayLike => (.like,.caller)
  | .iterable => (.iterable,.caller)
  | .buffer | .resizable | .grown | .shrunk | .immutable => (.array,.helper)

def primary (shape : Shape) := if shape = .iterable then list else src

def sample : V := .object record
def data (p : Program) := Arrays.build (some arrayProto) 2 [some (.primitive p.first),some sample]

def input (p : Program) : Shape → Object
  | .array => data p
  | .like => ((ordinary.put lengthKey (.fresh (num 2))).put (indexKey 0) (.fresh (.primitive p.first))).put
      (indexKey 1) (.fresh sample)
  | .iterable => ordinary.put iteratorKey (.fresh (.object openIt))

def sampleProto := TypedStaticGate.Id.lengthObject

def prototype : Object :=
  (ordinary.put Conversion.toStringKey (.data (.object TypedStaticGate.Id.fromFn) true false true)).put
    Conversion.valueOfKey (.data (.object TypedStaticGate.Id.ofFn) true false true)

def initial (p : Program) (shape : Shape) : Memory :=
  let h := (base (input p shape)).setNode list (data p)
  (h.setNode sampleProto prototype).setNode record {prototype:=some sampleProto}

def exoticKey : Key := .symbol Symbols.Constant.toPrimitive.id
def keys : Hooks → List (Key × ObjectId)
  | .exotic _ => [(exoticKey,method),(Conversion.valueOfKey,valueOf)]
  | .ordinary _ => [(Conversion.valueOfKey,valueOf),(Conversion.toStringKey,getter)]
  | .direct => [(Conversion.valueOfKey,valueOf)]

def events : Hooks → List Event
  | .exotic _ => [.exotic]
  | .ordinary _ => [.valueOf,.toString]
  | .direct => [.valueOf]

def emitBlank (h : Memory) : Outcome State V :=
  let (id,t) := h.allocate ordinary
  (.normal (.object id),t)

def complete (abrupt : Bool) (h : Memory) : Outcome State V :=
  if abrupt then exception h else emitBlank h

def primitive (hooks : Hooks) (fn : ObjectId) (args : List V) (h : Memory) : Outcome State V :=
  match hooks with
  | .exotic abrupt =>
    if fn = method ∧ args = [Conversion.Exotic.argument (some .number)] then
      complete abrupt (emit h .exotic)
    else if fn = valueOf ∧ args = [] then (.normal .undef,emit h .valueOf)
    else unsupported h
  | .ordinary abrupt =>
    if fn = valueOf ∧ args = [] then emitBlank (emit h .valueOf)
    else if fn = getter ∧ args = [] then complete abrupt (emit h .toString)
    else unsupported h
  | .direct =>
    if fn = valueOf ∧ args = [] then exception (emit h .valueOf)
    else unsupported h

def cursor (shape : Shape) (h : Memory) : Cursor :=
  ⟨some (primary shape),.value,h.extra.log.length-1⟩

def advance (shape : Shape) (h : Memory) : Outcome State V :=
  let current := Iteration.Indexed.World.mk h (cursor shape h)
  match Iteration.Indexed.next (Iteration.Indexed.plain TypedStaticValues.proto) current with
  | some (id,out) => (.normal (.object id),emit out.heap .advance)
  | none => unsupported h

def call (hooks : Hooks) (shape : Shape) : Calls State := fun fn self args h =>
  if self = sample then primitive hooks fn args h
  else if args ≠ [] then unsupported h
  else if fn = openIt ∧ self = .object src ∧ h.extra.log = [] then
    (.normal (.object iter),emit h .openIt)
  else if fn = next ∧ self = .object iter then advance shape h
  else unsupported h

def install (invoke : Calls State) (h : Memory) : List (Key × ObjectId) → Option Memory
  | [] => some h
  | (k,fn)::rest => do
    let (.normal true,t) ← Objects.set invoke h record k (.object fn) sample h.nodes.length | none
    install invoke t rest

def ready (p : Program) (s : Shape) :=
  install (call p.hooks s) (initial p s) (keys p.hooks)

inductive Installed (invoke : Calls State) : Memory → List (Key × ObjectId) → Memory → Prop where
  | nil : Installed invoke h [] h
  | cons : TypedArrayIndex.Classified k .ordinary →
      Objects.Set invoke h record k (.object fn) sample h.nodes.length (.normal true,t) →
      Installed invoke t ks u → Installed invoke h ((k,fn)::ks) u

theorem installed {p : Program} {s : Shape} {h : Memory}
    (ok : ready p s = some h) :
    Installed (call p.hooks s) (initial p s) (keys p.hooks) h := by
  have all : ∀ kv ∈ keys p.hooks, TypedArrayIndex.Classified kv.1 .ordinary := by
    have value : TypedArrayIndex.Classified Conversion.valueOfKey .ordinary :=
      TypedArrayIndex.classified_iff.mp rfl
    have text : TypedArrayIndex.Classified Conversion.toStringKey .ordinary :=
      TypedArrayIndex.classified_iff.mp rfl
    intro kv used
    cases tag : p.hooks <;> rw [tag] at used <;> simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at used
    · rcases used with rfl | rfl
      · exact .symbol
      · exact value
    · rcases used with rfl | rfl
      · exact value
      · exact text
    · cases used;exact value
  rw [ready] at ok
  generalize keys p.hooks = fields at all ok ⊢
  generalize initial p s = before at ok ⊢
  induction fields generalizing before with
  | nil => cases ok;exact .nil
  | cons kv rest ih =>
    obtain ⟨k,fn⟩ := kv
    obtain ⟨⟨result,t⟩,write,done⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | normal b =>
      cases b
      · cases done
      · exact .cons (all _ (.head _)) (set_iff.mpr write)
          (ih (fun kv member => all kv (.tail _ member)) t done)
    | _ => cases done
end JsProof.Test262.TypedInputHooks

import Test262TypedStaticAbruptSyntax
import ObjectOutcomeTrace

/-!
The mapper and valueOf mutate the same variable. Its projection is a
private ordinary slot. No code in this fragment can reach the newly
allocated target through the closure. All property reads and valueOf
calls take place before scalar conversion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticAbrupt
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
open TypedArrays.Static (Context Input Frame Phase End Ops Runs run)
open TypedArrays.Species (number)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assign (lengthKey)


open TypedStaticGate (Method)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Encoding Update)
open TypedArraySetup (Request)

open Iteration.Indexed (Cursor)
open TypedStaticGate (iteratorKey ordinary errorObject intrinsic concrete)
open TypedColumn (normalize image)
open TypedArrays.Static (Compatible)

open TypedArrayIndex (Snapshot region successive)
open TypedArraySetup (factories)
open DataViews (replay recorded)
open TypedStaticValues (State Memory Batch Source)

open TypedStaticStore (slots request record Valid Committed)

open TypedStaticValues (mapId unsupported exception)

def returning := mapId+1
def throwing := returning+1
def variableId := TypedStaticGate.Id.record
def method1 := TypedStaticGate.Id.valueOf
def method2 := TypedStaticGate.Id.method
def primitiveKey := Symbols.Constant.toPrimitive.id

def Action.source : Action → Source
  | .from a b => .array [some (.primitive a),some (.object throwing),some (.primitive b)]
  | .ofItems .. => .items [.object returning,.object throwing,.object returning]

def Action.firstValue : Action → Datum
  | .from v _ | .ofItems v .. => v

def Action.expect : Action → V
  | .from .. => .object throwing
  | .ofItems _ _ _ x => .primitive (.text x)

def Action.starts : Action → V
  | .from .. => .undef
  | .ofItems .. => flag false

def Action.needsMap : Action → Bool
  | .from .. => true
  | _ => false

def Program.batch (p : Program) : Batch :=
  ⟨.direct p.family,p.action.source,false,.absent,.raises true⟩

def Program.context (p : Program) (mapped : Bool) : Context :=
  if mapped then
    ⟨.object TypedStaticGate.Id.typed,
      .from (.object TypedStaticGate.Id.src) (.object mapId) .undef TypedStaticGate.symbol⟩
  else p.batch.context

def mark (h : Memory) (x : V) :=
  h.setNode variableId (ordinary.put (key "lastValue") (.fresh x))

def initial (p : Program) (m : V) : Memory :=
  let h := TypedStaticValues.initial p.action.source
  mark {h with nodes:=h.nodes ++ [
    ordinary.put Conversion.valueOfKey (.fresh (.object method1)),
    ordinary.put Conversion.valueOfKey (.fresh (.object method2))]} m

def note (h : Memory) (self : V) (args : List V) :=
  {h with extra:={h.extra with mapped:=h.extra.mapped ++ [(self,args)]}}

def call (p : Program) : Calls State := fun fn self args h =>
  if fn = mapId then
    match args with
    | [x,_] => (.normal x,mark (note h self args) x)
    | _ => unsupported h
  else if fn = method1 ∧ self = .object returning ∧ args = [] then
    match p.action with
    | .ofItems x label .. =>
      (.normal (.primitive x),mark (note h self args) (.primitive (.text label)))
    | _ => unsupported h
  else if fn = method2 ∧ self = .object throwing ∧ args = [] then
    let t := note h self args
    match p.action with
    | .ofItems _ _ label _ => exception (mark t (.primitive (.text label)))
    | .from .. => exception t
  else TypedStaticValues.call p.batch fn self args h

def callable (p : Program) (h : Memory) (id : ObjectId) :=
  decide (id = method1 ∨ id = method2) || (TypedStaticValues.hooks p.batch).callable h id

def coercion (p : Program) : Conversion.Operations State where
  get h i k := get (call p) h i k (.object i) h.nodes.length
  callable h v := match v with
    | .object i => callable p h i
    | _ => false
  call h fn self args := do
    let .object i := fn | none
    return call p i self args h

def put (p : Program) (h : Memory) (id i : Nat) (v : V) :=
  Outcome.after (TypedPrimitive.raw (coercion p) primitiveKey h v)
    fun d u => TypedStaticValues.write p.batch.g.big p.batch.input.size u id i (.primitive d)

def ops (p : Program) (e : Element) : Ops State :=
  {TypedStaticValues.ops p.batch e with hooks:=⟨call p,callable p⟩,put:=put p}

variable {p : Program} {h t : Memory} {id i : Nat} {v e : V}

def Lookup (p : Program) (m : V) :=
  let h := initial p m
  let op := p.action.source.method
  let id := TypedStaticGate.Id.typed
  Get (call p) h id (key op.name) (.object id) h.nodes.length
    (.normal (.object op.id),h)

theorem lookup (p : Program) (m : V) : Lookup p m := by
  unfold Lookup
  dsimp only
  cases p.action.source.method <;> exact get_iff.mpr rfl

theorem initialized (p : Program) (m : V) :
    Iteration.Indexed.read (initial p m) variableId (key "lastValue") = some m := rfl

theorem size (p : Program) : p.batch.input.size = 3 := by
  change p.action.source.size = 3
  cases p.action <;> rfl

theorem agrees (p : Program) (a b : Element) : Compatible (ops p a) (ops p b) := by
  have small : p.batch.input.size ≤ 4096 := by
    change p.action.source.size ≤ 4096
    cases p.action <;> exact (show 3 ≤ 4096 by decide)
  exact ⟨rfl,rfl,rfl,rfl,rfl,(TypedStaticValues.compatible small a b).validates⟩

theorem caught (threw : TypedPrimitive.raw (coercion p) primitiveKey h v =
    some (.throwValue e,t)) (id i : Nat) : put p h id i v = some (.throwValue e,t) := by
  rw [put,Outcome.after,threw];rfl

theorem prior {out} (ran : put p h id i v = some out) :
    Outcome.Follows
      (fun answer => ∃ raw,
        Conversion.Exotic.Converts (coercion p) primitiveKey h (some .number) v raw ∧
        TypedPrimitive.datum raw = some answer)
      (fun d u z => TypedStaticValues.write p.batch.g.big p.batch.input.size u id i
        (.primitive d) = some z) out :=
  (Outcome.after_iff (fun ⟨_,_⟩ => TypedPrimitive.raw_iff) (fun _ _ => Iff.rfl)).mp ran
end JsProof.Test262.TypedStaticAbrupt

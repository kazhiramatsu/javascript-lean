import FlowKeyedGetRecord
import FlowBufferConvert
import FlowKeyedTableBuild
import FlowLinearComponent
import Test262KeyedRecord

/-!
Only approved valueOf hooks can increment the counter. Use the
ordinary conversion and number plans for GetSetRecord so effects
from coercion reach subsequent method reads and exception checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedRecordComposition
open Values Objects Flow.Linear KeyedRecord
open GeneratorMeta (V key flag num)
open ObjectBox (World)
open CompoundAccess (plain)
open KeyedGate (Trace)
variable {s t : KeyedRecord.State} {h u : World} {i : ObjectId} {v : V} {k : Key}
  {op : KeyedRecord.Operation} {c : Call} {e : KeyedRecord.Expr} {sh : KeyedRecord.Shape}
  {xs ys : List Cmd} {p : KeyedRecord.Program} {strict : Bool}


abbrev Hook := Code World (Objects.Completion V)

def read (i : ObjectId) (k : Key) : Hook :=
  .read fun h => fetch (ObjectBox.read h i k) fun x => .done (.normal x)

theorem read_eq (i : ObjectId) (k : Key) (h : World) :
    effect (read i k) h = readData h i k := by
  rw [read,effect,Flow.Linear.lookup,readData];rfl

def callback (fn self : V) (args : List V) : Hook :=
  match fn,self with
  | .object id,.object i => .read fun h =>
    insist args.isEmpty <|
    fetch (KeyedTable.verifyRead h i Conversion.valueOfKey fn) fun _ =>
    fetch (ObjectBox.functionResult h id) fun v =>
    fetch (counter h) fun n =>
      .write (ObjectBox.put h "coercionCalls" (.primitive (.number (.ofNat (n+1))))) (.done (.normal v))
  | _,_ => .blocked "unsupported conversion hook"

theorem callback_eq (fn self : V) (args : List V) (h : World) :
    effect (callback fn self args) h = convertCall h fn self args := by
  cases fn with
  | object id =>
    cases self with
    | object i =>
      rw [callback,effect,Flow.Linear.test,convertCall]
      apply continue_eq;intro _
      rw [Flow.Linear.lookup]
      apply continue_eq;intro _
      rw [Flow.Linear.lookup]
      apply continue_eq;intro _
      rw [Flow.Linear.lookup];rfl
    | _ => rfl
  | _ => rfl

theorem counted {id : ObjectId} {args : List V}
    (ok : Trace (callback (.object id) (.object i) args) h (.normal v) u) :
    args = [] ∧ ClassBoxed.Data h i Conversion.valueOfKey (.object id) ∧
      ObjectBox.functionResult h id = some v ∧
      ∃ n, counter h = some n ∧
        u = ObjectBox.put h "coercionCalls" (.primitive (.number (.ofNat (n+1)))) := by
  rw [Trace,trace_iff,callback_eq] at ok;exact incremented ok

def methods : Flow.Coercion.Methods ObjectBox.State Empty Empty where
  get := read
  callable := conversion.callable
  call := callback

theorem models : Flow.Coercion.Models machine methods conversion := by
  refine ⟨?_,fun _ _ => rfl,?_⟩
  · intro i k h out t
    change Flow.Runs machine (read i k) h out t ↔ readData h i k = some (out,t)
    rw [runs_iff,read_eq]
  · intro fn self args h out t
    change Flow.Runs machine (callback fn self args) h out t ↔ convertCall h fn self args = some (out,t)
    rw [runs_iff,callback_eq]

def acquire : KeyedGetRecord.Methods ObjectBox.State where
  read := read
  number := BufferConversion.numeric methods numeric

theorem acquisition : KeyedGetRecord.Models acquire ops :=
  ⟨read_eq,fun v h => BufferConversion.numeric_eq (ops := numeric) models v h⟩

theorem number_iff {reply : Objects.Completion Number} :
    Trace (acquire.number v) h reply u ↔
      Strings.Coerced numeric h v .number numeric.codec.asNumber (reply,u) := by
  rw [Trace,trace_iff,acquisition.number,conversion_iff]

end JsProof.Test262.KeyedRecordComposition

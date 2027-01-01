import FlowKeyedGate
import FlowObjectEffect
import FlowLinearOptional
import ObjectKeyedRecordLaws

/-!
GetSetRecord uses three ordered property reads and a potentially
effectful size conversion. Every abrupt result keeps its current
heap. A rejected receiver skips all four operations. The same
machine supports ordinary data and native collection getters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedGetRecord
open Values Objects Flow.Linear
open Keyed (RecordOps Size Slots)
open KeyedGate (Trace)
open Flow.ObjectEffect (next)
variable {S A B : Type} {h t : Heap S}


abbrev Plan (S A : Type) := Code (Heap S) (Objects.Completion A)

structure Methods (S : Type) where
  read : ObjectId → Key → Plan S Objects.Value
  number : Objects.Value → Plan S Number

structure Models (m : Methods S) (ops : RecordOps S) : Prop where
  read : ∀ i k h, effect (m.read i k) h = ops.read h i k
  number : ∀ v h, effect (m.number v) h = ops.number h v

variable {m : Methods S} {ops : RecordOps S}

theorem next_eq {first : Plan S A} {tail : A → Plan S B}
    {out : Option (Outcome S A)} {k : A → Heap S → Option (Outcome S B)}
    (one : effect first h = out)
    (later : ∀ a t, effect (tail a) t = k a t) :
    effect (next first tail) h = (out >>= fun r => r.bind k) := by
  rw [next,Flow.Linear.sequence,one]
  apply continue_eq
  rintro ⟨c,t⟩
  cases c with
  | normal a => exact later a t
  | _ => rfl

def asMethod (ops : RecordOps S) : Objects.Value → Plan S ObjectId
  | .object i => .read fun t =>
      if ops.callable t i then .done (.normal i) else .done .typeError
  | _ => .done .typeError

def readMethod (m : Methods S) (ops : RecordOps S) (i : ObjectId) (k : Key) :=
  next (m.read i k) (asMethod ops)

theorem readMethod_eq (valid : Models m ops) (i : ObjectId) (k : Key) (h : Heap S) :
    effect (readMethod m ops i k) h = Keyed.readMethod ops h i k := by
  rw [readMethod,Keyed.readMethod]
  apply next_eq (valid.read i k h)
  intro value t
  cases value with
  | object i => rw [asMethod,effect];dsimp only;cases ops.callable t i <;> rfl
  | _ => rfl

def asSize (ops : RecordOps S) (n : Number) : Plan S Size :=
  if n = .nan then .done .typeError
  else
    match ArraySearch.truncate n with
    | .natural count => .done (.normal (.finite count))
    | .posInfinity => .done (.normal .infinite)
    | _ => .read fun s =>
      let (e,t) := ops.range s
      .write t (.done (.throwValue e))

def size (m : Methods S) (ops : RecordOps S) (i : ObjectId) : Plan S Size :=
  next (m.read i Keyed.sizeKey) fun raw => next (m.number raw) (asSize ops)

theorem size_eq (valid : Models m ops) (i : ObjectId) (h : Heap S) :
    effect (size m ops i) h = Keyed.readSize ops h i := by
  rw [size,Keyed.readSize]
  apply next_eq (valid.read ..)
  intro v t
  apply next_eq (valid.number ..)
  intro n u
  unfold asSize Keyed.sizeValue
  split
  · rfl
  · cases ArraySearch.truncate n <;> rfl

def finish (m : Methods S) (ops : RecordOps S) (i : ObjectId) (count : Size) : Plan S Keyed.Record :=
  next (readMethod m ops i Keyed.hasKey) fun has =>
  next (readMethod m ops i Keyed.keysKey) fun keys => .done (.normal ⟨i,count,has,keys⟩)

theorem finish_eq (valid : Models m ops) (i : ObjectId) (count : Size) (h : Heap S) :
    effect (finish m ops i count) h = Keyed.methods ops h i count := by
  rw [finish,Keyed.methods]
  apply next_eq (readMethod_eq valid ..)
  intro has t
  apply next_eq (readMethod_eq valid ..)
  intro keys u;rfl

def record (m : Methods S) (ops : RecordOps S) : Objects.Value → Plan S Keyed.Record
  | .object i => next (size m ops i) (finish m ops i)
  | _ => .done .typeError

theorem record_eq (valid : Models m ops) (v : Objects.Value) (h : Heap S) :
    effect (record m ops v) h = Keyed.record ops h v := by
  cases v with
  | object i =>
    rw [record,Keyed.record]
    exact next_eq (size_eq valid i h) (finish_eq valid i)
  | _ => rfl

theorem record_iff (valid : Models m ops) {i : ObjectId} {r : Keyed.Record} :
    Trace (record m ops (.object i)) h (.normal r) t ↔ Keyed.ReadRecord ops h i r t := by
  rw [Trace,trace_iff,record_eq valid,Keyed.record_iff]

def prepare (m : Methods S) (ops : RecordOps S) (slots : Slots) (self other : Objects.Value) :=
  KeyedGate.invoke slots .set self (fun _ => record m ops other)

theorem prepare_eq (valid : Models m ops) (slots : Slots) (self other : Objects.Value) (h : Heap S) :
    effect (prepare m ops slots self other) h = Keyed.prepare ops slots h self other := by
  rw [prepare,KeyedGate.invoke_eq,Keyed.prepare]
  cases self with
  | object i => rw [Keyed.enter,Keyed.enter];split
                · exact record_eq valid other h
                · rfl
  | _ => rfl

theorem receiver_first {slots : Slots} {self : Objects.Value}
    (bad : Keyed.slot slots self ≠ some .set) (other : Objects.Value) :
    prepare m ops slots self other = .done .typeError := KeyedGate.rejected bad

end JsProof.Test262.KeyedGetRecord

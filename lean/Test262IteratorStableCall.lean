import Test262IteratorStableRead
import Test262CompoundNumbers
import NumberOrder

/-!
Use the existing binary64 arithmetic on the numeric path. BigInt
strictly stays BigInt in the mapper. The pair predicate compares its
mathematical value against the exact literal 2 or 4. The coercions of
a previous helper result are not reused as the next callback input.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Fixed SetRead)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar conversion load observed)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image Site owner extent span)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory Plan initial operations emitted)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat site name)
open Assign (lengthKey indexKey)

open JsProof.Test262.Compound.ArithmeticNumber (sum remainder)
open IteratorResizeCallback (callbackId)
set_option exponentiation.threshold 4096

def equalNat (n : Nat) : V → Option Bool
  | .primitive (.big k) => some (decide (k = Int.ofNat n))
  | .primitive (.number x) => some (x.strictEqual (.ofNat n))
  | .primitive .undef => some false
  | _ => none

def pairTest (v : V) : Option Bool := do
  if ← equalNat 2 v then return true
  equalNat 4 v

theorem pair_two (big : Bool) : pairTest (emitted big 2) = some true := by cases big <;> rfl
theorem pair_four (big : Bool) : pairTest (emitted big 4) = some true := by cases big <;> rfl

def divisible (d : Nat) (v : V) : Option Bool := do
  let rem ← remainder (← observed v) (.ofNat d)
  return rem.strictEqual .posZero

def Handler.test (v : V) : Handler → Option Bool
  | .thirds => divisible 3 v
  | .even => divisible 2 v
  | .high => do return (Number.ofNat 10).lt (← observed v)
  | .pair => pairTest v
  | .guardedEven => if v = .undef then some false else divisible 2 v
  | _ => none

def increment : Datum → Option Datum
  | .big n => some (.big (n + 1))
  | .number v => (sum v (.ofNat 1)).map Datum.number
  | _ => none

theorem no_coercion (i : Int) : increment (.big i) = some (.big (i+1)) := rfl

def input (fold : Bool) (args : List V) : Option (Datum × V) :=
  match fold,args with
  | false,[.primitive x,index,.object i] | true,[_,.primitive x,index,.object i] =>
    if i = owner then some (x,index) else none
  | _,_ => none

def append (h : Memory) (d : Datum) :=
  {h with extra:={h.extra with logRev:=d::h.extra.logRev}}

def Handler.result (f : Handler) (h : Memory) (v : Datum) (index : V) :
    Option (Outcome State V) := do
  match f with
  | .collect | .left | .right => return (.normal .undef,append h v)
  | .gather =>
    guard (decide (index = ArrayFrom.index h.extra.logRev.length))
    return (.normal (.primitive (← increment v)),append h v)
  | _ => return (.normal (.primitive (.flag (← f.test (.primitive v)))),h)

def Query.invoke (q : Query) (h : Memory) (arg : Invocation) : Option (Outcome State V) := do
  guard (decide (arg.callback = .object callbackId ∧ arg.thisArg = .undef))
  let (v,index) ← input q.method.folds arg.args
  q.fn.result h v index

theorem invoked {q : Query} {h arg t} (ok : q.invoke h arg = some t) :
    arg.callback = .object callbackId ∧ arg.thisArg = .undef ∧
    ∃ v index, input q.method.folds arg.args = some (v,index) ∧
      q.fn.result h v index = some t := by
  obtain ⟨_,cb,rest⟩ := unpack ok
  obtain ⟨⟨v,index⟩,read,result⟩ := unpack rest
  obtain ⟨id,thisArg⟩ := of_decide_eq_true (guarded cb)
  exact ⟨id,thisArg,v,index,read,result⟩

theorem mapped {h v index t} (ok : Handler.gather.result h v index = some t) :
    index = ArrayFrom.index h.extra.logRev.length ∧
    ∃ x, increment v = some x ∧ t = (.normal (.primitive x),append h v) := by
  obtain ⟨_,matched,rest⟩ := unpack ok
  obtain ⟨x,call,eq⟩ := unpack rest
  cases eq
  exact ⟨of_decide_eq_true (guarded matched),x,call,rfl⟩

def Query.plan (q : Query) (vs : Views) (s : Buffer) : Plan := ⟨s,vs.get q.view,none⟩

def Query.ops (q : Query) (vs : Views) (s : Buffer) (big : Bool) :=
  operations (q.plan vs s) big q.invoke

def Query.request (q : Query) : ArrayCallback.Request :=
  ⟨q.method,.object owner,.object callbackId,
    if q.method.folds then some (.primitive (.text seed)) else none⟩

def Query.run (q : Query) (vs : Views) (s : Buffer) (big : Bool) :=
  ArrayCallback.run (q.ops vs s big) initial q.request 8
end JsProof.Test262.IteratorStable

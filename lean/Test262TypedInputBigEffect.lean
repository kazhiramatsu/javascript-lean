import Test262TypedInputBigMachine

/-!
The same input trace admits every element-kind instantiation after
choosing the corresponding physical write interpretation. A normal
completion validates both the constructor's prefix and its final image
after applying any mutable argument factory.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputBig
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
open TypedInputHooks (Stage route)
open TypedSetBigInt (Command Answer)
open TypedSetGate.Read (literal)
open TypedSetBigInt.Read (tests value power nextLine)

inductive Answered (xs : List V) (s : Carrier) (out : End State) (e : Element) (f : Factory) :
    Answer → Prop where
  | typeError : out.phase = .put → out.status = .typeError → out.heap.extra.raw = [] →
      out.heap.extra.error = none → Answered xs s out e f .typeError
  | syntaxError {id : ObjectId} : out.phase = .put → out.heap.extra.raw = [] →
      out.heap.extra.error = some id → out.status = .throwValue (.object id) →
      out.heap.node id = some syntaxObject → Answered xs s out e f .syntaxError
  | values : out.phase = .result → out.status = .normal (.object (location xs s).target) →
      out.heap.extra.raw.length = xs.length → out.heap.extra.error = none →
      Stored (location xs s) e out.heap.extra.raw ys →
      (∀ le, ∃ log, TypedColumn.Built true out.heap.extra.raw ys e f le log) →
      Answered xs s out e f (.values ys)

variable {s : Carrier} {xs : List V} {out : End State} {ans : Answer} {f : Factory}
  {flags : Features} {e : Element} {members : List Element}

theorem answered (prepared : Prepared xs s out) (control : accepts xs s out ans = true)
    (decoded : decoded e out.heap.extra.raw ans = true)
    (off : flags.immutable = false) (visit : f ∈ flags.factories) :
    Answered xs s out e f ans := by
  cases ans with
  | typeError =>
    obtain ⟨phase,status,raw,error⟩ := of_decide_eq_true control
    exact .typeError phase status raw error
  | syntaxError =>
    rw [accepts] at control
    cases id : out.heap.extra.error with
    | none => rw [id] at control;cases control
    | some i =>
      rw [id] at control
      obtain ⟨phase,raw,status,proto⟩ := of_decide_eq_true control
      exact .syntaxError phase raw id status proto
  | values ys =>
    obtain ⟨phase,status,size,error⟩ := of_decide_eq_true control
    obtain ⟨good,values⟩ := Bool.and_eq_true_iff.mp decoded
    have convert := of_decide_eq_true values
    exact .values phase status size error (stored prepared.1 (Nat.le_of_eq size) convert)
      (TypedColumn.built (via:=true) (flags:=flags) good convert (fun _ => off) visit)

structure Derived (xs : List V) (ans : Answer) (e : Element) (f : Factory) (out : End State) :
    Prop where
  literal : Arrays.literal (some TypedStaticGate.Id.arrayProto) (xs.map some) = some (data xs)
  family : TypedArrayWrite.isBig e = true
  action : Constructs (machine (route f).1) e request (initial xs (route f).1) out
  only : ∀ other, Constructs (machine (route f).1) e request (initial xs (route f).1) other →
    other = out
  generated : Prepared xs (route f).1 out
  assertions : Answered xs (route f).1 out e f ans

theorem derived (kind : TypedArrayWrite.isBig e = true)
    (ok : probe (route f).1 xs ans members = true) (known : e ∈ members)
    (off : flags.immutable = false) (visit : f ∈ flags.factories) :
    ∃ out, Derived xs ans e f out := by
  rw [probe] at ok
  cases act : exec xs (route f).1 <;> rw [act] at ok
  · cases ok
  rename_i z
  obtain ⟨valid,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨prepared,post⟩ := Bool.and_eq_true_iff.mp valid
  have ready : Prepared xs (route f).1 z := of_decide_eq_true prepared
  have done := (simulation _ _ e).construction (TypedArrays.ObjectInput.evaluated act)
  refine ⟨z,?_,kind,done,fun _ other => other.unique done,ready,answered ready post
    ((Values.checked_all _ _).mp all _ known) off visit⟩
  rw [Arrays.literal,List.length_map,ite_eq_left (Nat.le_trans ready.1 (by decide))]
  rfl

set_option exponentiation.threshold 4096 in
set_option maxHeartbeats 1200000 in
theorem any_number (x : Number) (s : Carrier) :
    probe s [.primitive (.number x)] .typeError TypedArrayFamily.bigints = true := by
  have uniform : (fun y : Number => probe s [.primitive (.number y)] .typeError
      TypedArrayFamily.bigints) = (fun _ => true) := by
    cases s <;> kernel_rfl
  exact congrFun uniform x

theorem power (pow : Number → Number → Number) (s : Carrier) :
    probe s [.primitive (.number (pow (.ofNat 2) (.ofNat 63)))] .typeError
      TypedArrayFamily.bigints = true := any_number _ _
end JsProof.Test262.TypedInputBig

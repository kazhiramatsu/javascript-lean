import Test262TypedCallbackImage

/-!
The same trace controls the receiver's byte read, callback arguments,
this binding, returned value and assertion outcomes. A thrown value can
only satisfy the requested exception class. No callback effect leaks
into another constructor-factory visit.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallback
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)

open TypedArrays.Callback (Traversal)
open TypedArrayStates (Layout)

def Bound (mode : Bool) (c : Call) (call : Invocation) (h : Memory)
    (out : Outcome Log V) :=
  call.callback = .object callbackId ∧
    ∃ self t, ArrayCallback.BindsThis noBox globalId h mode call.thisArg self t ∧
      c.answer.run call.args = some out.1 ∧
      out.2 = {t with extra:={t.extra with frames:=⟨call,self⟩::t.extra.frames}}

variable {p : Program} {c : Call} {mode little half : Bool} {h : Memory}
  {k : Element} {f : Factory} {mem : DataViews.Bytes} {out : Trail Log}

theorem bound {result : Outcome Log V}
    (ok : invoke mode c h call = some result) : Bound mode c call h result := by
  obtain ⟨_,name,rest⟩ := unpack ok
  obtain ⟨⟨self,t⟩,bind,rest⟩ := unpack rest
  obtain ⟨answer,response,done⟩ := unpack rest
  cases done
  exact ⟨of_decide_eq_true (guarded name),self,t,ArrayCallback.bindThis_iff.mp bind,response,rfl⟩

theorem implicit (mode : Bool) (h : Memory) :
    ArrayCallback.BindsThis noBox globalId h mode .undef (Val.implicitThis.run mode) h := by
  cases mode
  · exact .undef
  · exact .exactValue

def matched (status : Exit) (answer : Objects.Completion V) : Prop :=
  match status with
  | .normal => ∃ x, answer = .normal x
  | .testError => answer = .throwValue (.object errorId)
  | .typeError => answer = .typeError

theorem matched_exit {status : Exit} {answer : Objects.Completion V}
    (ok : goodExit status answer = true) : matched status answer := by
  cases answer with
  | normal x => obtain rfl := of_decide_eq_true ok; exact ⟨x,rfl⟩
  | typeError => obtain rfl := of_decide_eq_true ok; rfl
  | throwValue v =>
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true ok
    rfl

def Observations (p : Program) (mode : Bool) (c : Call) (out : Trail Log) :=
  ∀ test ∈ c.assertions, test.actual.run p c out = some (test.expected.run mode)

structure Confirmed (p : Program) (mode : Bool) (c : Call) : Prop where
  checked : ∃ out dest, execute p mode c = some out ∧ destination p c out = some dest ∧
    dest.checked p.family = true ∧ matched c.exit out.result ∧ Observations p mode c out

theorem confirmed (ok : c.check p mode = true) : Confirmed p mode c := by
  cases run : execute p mode c with
  | none => rw [Call.check,run] at ok;cases ok
  | some trail =>
    cases result : destination p c trail with
    | none =>
      rw [Call.check,run] at ok
      dsimp only [Id.run] at ok
      rw [result] at ok
      cases ok
    | some dest =>
      rw [Call.check,run] at ok
      dsimp only [Id.run] at ok
      rw [result] at ok
      obtain ⟨head,tests⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨answer,built⟩ := Bool.and_eq_true_iff.mp head
      exact ⟨trail,dest,run,result,built,matched_exit answer,fun test present =>
        of_decide_eq_true ((Values.checked_all _ _).mp tests test present)⟩

theorem physical (ready : Prepared p.sample k f little mem)
    (steps : Traversal (machine p mode c) initial (machine p mode c).loop.begin 0 out)
    (seen : event ∈ out.events) :
    event.index < p.cells.length ∧
      event.slot = .normal (some ((p.sample.snapshot k f little mem).value event.index)) := by
  obtain ⟨state,pos,progress,x,inside,get,rfl⟩ := TypedArrays.Callback.visited steps seen
  have hit := TypedArrays.Callback.in_bounds inside
  rw [readback (p:=p) ready _ hit] at get
  cases get
  exact ⟨hit,rfl⟩

structure Run (p : Program) (mode : Bool) (c : Call) (k : Element) (f : Factory)
    (little : Bool) (mem : DataViews.Bytes) : Prop where
  lookup : Inherited (p.sample.request.layout k f) c.method
  dispatched : ∃ out dest, destination p c out = some dest ∧ dest.Real k little ∧
    Traversal (machine p mode c) initial (machine p mode c).loop.begin 0 out ∧
    (∀ event ∈ out.events, event.index < p.cells.length ∧
      event.slot = .normal (some ((p.sample.snapshot k f little mem).value event.index))) ∧
    (∀ event ∈ out.events, ∀ call, event.call = some call → ∃ prior result, Bound mode c call prior result) ∧
    matched c.exit out.result ∧ Observations p mode c out

theorem ran (checked : Confirmed p mode c) (ready : Prepared p.sample k f little mem)
    (small : p.cells.length ≤ Arrays.maxLength) (member : k ∈ p.family.elements half) :
    Run p mode c k f little mem := by
  obtain ⟨⟨trace,dest,run,output,cast,answer,tests⟩⟩ := checked
  have visit := (TypedArrays.Callback.checked (q:=machine p mode c) small run).1
  have steps : ArrayCallback.Visits (machine p mode c).loop initial
      (machine p mode c).loop.begin 0 trace := (ArrayCallback.scan_iff.mp run).1
  refine ⟨lookup _ _,trace,dest,output,built cast member little,visit,
    fun _ seen => physical ready visit seen,?_,answer,tests⟩
  intro event seen call called
  obtain ⟨prior,result,issued⟩ := steps.called seen called
  exact ⟨prior,result,bound issued⟩
end JsProof.Test262.TypedCallback

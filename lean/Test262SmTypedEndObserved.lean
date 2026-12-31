import Test262SmTypedEndChecks

/-!
Read both result fields through Get at each successful next. Assert SameValue against the expected pair taken from the caller. The result seen after the transfer belongs to a fresh object, even though its fields agree with the prior completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedEnd
open Objects
open Values (Number Datum Text)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSeries (cell)
open SmTypedDense (blank)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff Accepted Holds record)
open SmTypedAcross (source Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)
open TypedIterCore (projected bytes access Next start)
open IteratorIndexed (initial layout)
open SmTypedSeries (view)
open SmTypedClone (ValuesFit)
open SmTypedSet (bytesOf)

open SmTypedWalk (Inspected Seen)
open Indexed (viewNext finish)
open IteratorResult (valueKey doneKey)

def Asserted (out : Indexed.Answer StringScripts.State) (x : Expect) : Prop :=
  let h := out.2.heap
  ∃ v d, HarnessSelf.equal v x.item = true ∧ HarnessSelf.equal d (flag x.done) = true ∧
    ∀ call : Calls StringScripts.State,
      Get call h out.1 valueKey (.object out.1) 1 (.normal v,h) ∧
      Get call h out.1 doneKey (.object out.1) 1 (.normal d,h)

theorem compared_value {n : Nat}
    (read : Inspected layout out (some (.single (cell n)))) :
    Asserted out (expectValue n) := by
  obtain ⟨v,has,gets⟩ := read
  exact ⟨v,flag false,(HarnessSelf.same_iff ..).mpr has,(HarnessSelf.same_iff ..).mpr rfl,gets⟩

theorem compared_end (read : Inspected layout out none) : Asserted out expectEnd := by
  obtain ⟨v,has,gets⟩ := read
  exact ⟨v,flag true,(HarnessSelf.same_iff ..).mpr has,(HarnessSelf.same_iff ..).mpr rfl,gets⟩

inductive CheckedNext (s : Snapshot) : IteratorIndexed.Level → List Expect → IteratorIndexed.Level → Prop where
  | stop : CheckedNext s w [] w
  | step : viewNext layout (projected s .value) (TypedIterCore.bytes s) w = some (.normal out) →
      Asserted out x → CheckedNext s out.2 xs t → CheckedNext s w (x::xs) t

def LastTwo (s : Snapshot) (u : IteratorIndexed.Level) :=
  ∃ endCall, viewNext layout (projected s .value) (TypedIterCore.bytes s) u =
      some (.normal endCall) ∧ Asserted endCall expectEnd ∧
    ∀ after, viewNext layout (detached (projected s .value)) after endCall.2 =
      some (.normal (finish layout endCall.2)) ∧ Asserted (finish layout endCall.2) expectEnd

def Completed (s : Snapshot) (xs : List Expect) :=
  ∃ ys u, xs = ys ++ [expectEnd,expectEnd] ∧ CheckedNext s cursor.active ys u ∧ LastTwo s u

def Interrupted (s : Snapshot) (xs : List Expect) :=
  ∃ u, CheckedNext s cursor.active xs u ∧
    ∀ after, viewNext layout (detached (projected s .value)) after u = some .typeError

def Observed (p : Program) (s : Snapshot) :=
  Completed s p.completed ∧ Interrupted s p.full ∧ Interrupted s p.partialRun

theorem feedback {p : Program} {e le t} (ok : Checks p)
    (run : Scenario e p.x p.y le t) : Observed p ⟨view e 2,le,t⟩ := by
  unfold Observed
  rw [ok.shape.1,ok.shape.2.1,ok.shape.2.2]
  refine ⟨?_,?_,?_⟩
  · obtain ⟨_,_,done,_,_,stay⟩ := run.closed
    cases done with
    | next _ left first rest =>
      cases rest with
      | next _ right second rest =>
        cases rest with
        | finish _ final last _ =>
          exact ⟨p.both,_,rfl,.step left (compared_value first)
            (.step right (compared_value second) .stop),_,final,compared_end last,
            fun after => ⟨(stay after).1,compared_end (stay after).2.2.2⟩⟩
  · obtain ⟨_,active,_,_,bad⟩ := run.lastValue
    cases active with
    | read _ left _ first _ rest =>
      cases rest with
      | read _ right _ second _ rest =>
        cases rest with
        | stop => exact ⟨_,.step left (compared_value first)
            (.step right (compared_value second) .stop),bad⟩
  · obtain ⟨_,active,_,_,bad⟩ := run.firstValue
    cases active with
    | read _ left _ first _ rest =>
      cases rest with
      | stop => exact ⟨_,.step left (compared_value first) .stop,bad⟩

end JsProof.Test262.SmTypedEnd

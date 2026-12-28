import Test262TypedCallbackExtraRead

/-!
The ordinary-property projection performs both assignments with
the original receiver. Routing the string and symbol as ordinary
keys ensures the numeric backing store is unchanged.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackExtra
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
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)


def verify (p : Program) :=
  TypedArrayOrdinary.once TypedArrayOrdinary.start p.writes false [] && TypedCallback.verify p.task

structure Passed (p : Program) (mode : Bool) : Prop where
  written : TypedArrayOrdinary.Callback TypedArrayOrdinary.start p.writes false []
  callbacks : TypedCallback.Passed p.task mode

theorem sound {p : Program} (ok : verify p = true) (mode : Bool) : Passed p mode := by
  obtain ⟨writes,checked⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨TypedArrayOrdinary.callback_iff.mp writes,TypedCallback.sound checked mode⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p strict

theorem passBoth {raw header body : String} {ts : Tokens} {p : Program}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lexAll bind comment lex strict,parsed,sound ok strict⟩
end JsProof.Test262.TypedCallbackExtra

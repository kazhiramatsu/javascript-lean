import Test262TypedInputBigEffect

/-!
Every constructor/factory occurrence is certified. Reject ambiguous
helper configurations and keep TypeError and SyntaxError distinguishable.
The power result is universally quantified with no numeric assumption.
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

def test : Command → Bool
  | .power => true
  | .set xs ans =>
    probe .array xs ans TypedArrayFamily.bigints &&
    probe .like xs ans TypedArrayFamily.bigints &&
    probe .iterable xs ans TypedArrayFamily.bigints

def verify (p : Program) := !p.calls.isEmpty && p.calls.all test

inductive Commands (f : Factory) (e : Element) (pow : Number → Number → Number) :
    List Command → Prop where
  | nil : Commands f e pow []
  | cons : Derived (cmd.items (pow (.ofNat 2) (.ofNat 63))) cmd.answer e f out →
      Commands f e pow cs → Commands f e pow (cmd::cs)

inductive Group (p : Program) (pow : Number → Number → Number) : List Factory → Prop where
  | nil : Group p pow []
  | cons : Visits (fun e => Commands f e pow p.calls) TypedArrayFamily.bigints →
      Group p pow fs → Group p pow (f::fs)

def Passed (p : Program) :=
  p.calls ≠ [] ∧ ∀ flags : Features, flags.immutable = false →
    ∀ pow, Group p pow flags.factories

theorem cases_checked {cmd : Command} (ok : test cmd = true) (x : Number) (s : Carrier) :
    probe s (cmd.items x) cmd.answer TypedArrayFamily.bigints = true := by
  cases cmd with
  | power => exact any_number _ _
  | set xs ans =>
    obtain ⟨two,wrapped⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨direct,like⟩ := Bool.and_eq_true_iff.mp two
    cases s
    · exact direct
    · exact like
    · exact wrapped

theorem instantiated {cmds : List Command} {flags : Features} {f : Factory} {e : Element}
    (ok : cmds.all test = true) (selected : e ∈ TypedArrayFamily.bigints)
    (off : flags.immutable = false) (seen : f ∈ flags.factories)
    (pow : Number → Number → Number) : Commands f e pow cmds := by
  have big : TypedArrayWrite.isBig e = true :=
    member (family:=.big) (by decide) (half:=false) selected
  induction cmds with
  | nil => exact .nil
  | cons c cs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨_,check⟩ := derived big
      (cases_checked ok.1 (pow (.ofNat 2) (.ofNat 63)) _) selected off seen
    exact .cons check (ih ok.2)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨active,valid⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨(fun empty => by rw [empty] at active;cases active),?_⟩
  intro flags off pow
  suffices ∀ fs : List Factory, (∀ f ∈ fs, f ∈ flags.factories) → Group p pow fs by
    exact this _ (fun _ seen => seen)
  intro fs selected
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    exact .cons (TypedArrayFamily.visits_iff.mpr fun _ tag =>
      instantiated valid tag off (selected f (.head _)) pow)
      (ih fun _ seen => selected _ (.tail _ seen))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedInputBig

import Test262SmTypedSetGate

/-!
The target witness is captured once. The getter detaches before index zero is read. ToBigInt sees the returned string before testing whether the destination index is still valid. Completion includes the real post-conversion state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSet
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)



open TryCatch (World)
open TypedArrays
open TypedArrayStates (Layout)
open TypedArrays.Transfer (Context Phase Status)


abbrev Invalid (s : Text) := ∀ z, ¬ BigIntText.Literal s z
def invalid (s : Text) := decide (BigIntConversion.toBigInt (.primitive (.text s)) = some .syntaxError)
theorem invalid_iff {s} : invalid s = true ↔ Invalid s := by
  rw [invalid,decide_eq_true_eq,BigIntConversion.string_error]
def Captured (n : Nat) :=
  let s := (config .bigInt64 n).store (live .bigInt64 n)
  let g := TypedArrayInstances.Getter.buffer
  let h := projection .bigInt64 .prototype g.key
  let k := TypedArrayProperties.propertyKey g.key
  ∀ cb : Calls Unit, Get (TypedArrayInstances.dispatch s cb)
    h (address .prototype .bigInt64) k target 2 (.normal (.object bufferId),h)

def expected := Transfer.End.mk (.put 0) (.thrown (.object base.nodes.length)) failed

structure ErrorPath (n : Nat) (s : Text) : Prop where
  bounded : 0 < n ∧ n ≤ 4096
  made : Built .bigInt64 n
  invalid : Invalid s
  selected : (machine n s).info (before n) targetId = some ⟨n,true⟩
  readBuffer : Captured n
  detach : TypedArraySetup.Detached (config .bigInt64 n) (bytesOf .bigInt64 n)
  effect : Get (access s) (before n) 35 lengthKey (.object 35) (before n).nodes.length
    (.normal (num 1),after)
  gone : (machine n s).info after targetId = none
  read : Get (access s) after 35 (indexKey 0) (.object 35) after.nodes.length
    (.normal (.object 37),after)
  primitive : Conversion.Exotic.FromObject (conversion s) 0 after 37 (some .number)
    (.normal (.primitive (.text s)),converted)
  conversion : BigIntConversion.Converted (.primitive (.text s)) .syntaxError
  run : Transfer.Runs primary (machine n s) (before n) .start expected
  checked : Checked .syntax base {base with nodes:=failed.nodes}

theorem rejected {s} (bad : Invalid s) :
    put s after targetId 0 (.object 37) =
      some (.throwValue (.object base.nodes.length),failed) := by
  have cast : Conversion.Exotic.run (conversion s) 0 after (some .number) (.object 37) =
      some (.normal (.primitive (.text s)),converted) := rfl
  unfold put
  have done : guard (f:=Option) (targetId = targetId ∧ (0 : Nat) = 0) = some () := rfl
  exact repack done (repack cast (repack (BigIntConversion.string_error.mpr bad) rfl))

theorem executes {s n} (good : Built .bigInt64 n) (size : 0 < n) (bad : Invalid s) :
    Transfer.Runs primary (machine n s) (before n) .start expected := by
  let bound := Transfer.Info.mk n true
  let frame := Transfer.Frame.range targetId bound (some 0) (.ordinary 35) 1
  have inRange : Transfer.tick primary (machine n s) after frame =
      some (.read targetId 0 35 0 1,after) := by
    unfold frame bound Transfer.tick
    rw [Transfer.action,Transfer.choose,ite_eq_right (Nat.not_lt_of_ge size)]
    rfl
  refine Transfer.offset_normal (dst:=targetId) (t:=before n) (d:=.nan) rfl rfl ?_
  refine .next (Transfer.target_live (inspected good s)) ?_
  refine .next (t:=before n) (q:=.getLength targetId bound (some 0) 35)
    (Transfer.tick_iff.mp rfl) ?_
  refine .next (t:=after) (q:=.length targetId bound (some 0) 35 (num 1))
    (Transfer.tick_iff.mp rfl) ?_
  refine .next (t:=after) (q:=frame) (Transfer.tick_iff.mp rfl) ?_
  refine .next (Transfer.tick_iff.mp inRange) ?_
  exact Transfer.write_throws (x:=.object 37) (t:=after) (get_iff.mpr rfl) (rejected bad)

theorem error_path {s n} (size : 0 < n ∧ n ≤ 4096) (bad : Invalid s) : ErrorPath n s := by
  have initial := built .bigInt64 size.2
  have det := TypedArraySetup.detach (config .bigInt64 n) (bytesOf .bigInt64 n)
  exact ⟨size,initial,bad,inspected initial s,TypedArrayStates.inherited_getter det.readBuffer,
    det,get_iff.mpr rfl,removed n s,get_iff.mpr rfl,Conversion.Exotic.fromObject_iff.mp rfl,
    BigIntConversion.conversion_iff.mp (BigIntConversion.string_error.mpr bad),
    executes initial size.1 bad,ready.checked _⟩

theorem ErrorPath.only {n s z} (p : ErrorPath n s)
    (run : Transfer.Runs primary (machine n s) (before n) .start z) :
    z.phase = .put 0 ∧ z.status = .thrown (.object base.nodes.length) ∧
    z.heap.extra.cap = .detached ∧ z.heap.extra.events = [.length,.detached,.valueOf] := by
  rw [run.unique p.run]
  exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.SmTypedSet

import JModelUint8LimitStep

/-!
Translate the physical execution between arbitrary backing stores.
Each step optionally clears the same destination, decodes the supplied
text, stores its prefix and preserves every address outside the view.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Uint8LimitMemory
open Test262 Objects Objects.Uint8Text Test262.Uint8Store
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open Test262.Uint8Limit
open Uint8DecodeEntry (separate separate_iff)
open Objects.DataViews (Bytes)
open BufferMoveComposition (fill fill_eq)
section
variable {xs ys : List Nat} {cmd : Uint8Limit.Command} {cmds : List Uint8Limit.Command}
  {h k t : Bytes} {id : Nat} {le : Bool} {r : Decoded}

def clear (id : Nat) (cmd : Uint8Limit.Command) (xs : List Nat) : Code Bytes Unit :=
  if cmd.clear then fill id 0 (List.replicate xs.length 0) else .done ()

theorem clear_iff : Ends (clear id cmd xs) h () k ↔ Clear id h cmd xs k := by
  rw [clear,Clear]
  cases cmd.clear with
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl,AsyncMachine.relation,Flow.Linear.store_iff,fill_eq]
  | false =>
    rw [ite_eq_right (by decide : ¬false = true),ite_eq_right (by decide : ¬false = true),
      AsyncMachine.relation,Flow.Linear.runs_iff,effect,Option.some.injEq,Prod.mk.injEq]
    exact ⟨And.right,fun same => ⟨rfl,same⟩⟩

def Decoding (cmd : Uint8Limit.Command) (xs : List Nat) (r : Decoded) (k : Bytes) :=
  let q := cmd.request xs
  ∃ c out, Uint8Decode.Accepted q c ∧
    Ends (Uint8DecodeScan.decode (Uint8Encode.url c) (Uint8Decode.mode c)
      q.input (Uint8Decode.cap q.target)) k r k ∧
    Committed (.full (cmd.pre xs)) r out ∧ Observed (cmd.claim xs) out ∧
    cmd.post xs = r.bytes ++ (cmd.pre xs).drop r.written

theorem decoding_iff : Decoding cmd xs r k ↔ Transfer cmd xs r := by
  constructor
  · rintro ⟨c,out,options,decoded,rest⟩
    exact ⟨c,out,options,(Uint8DecodeScan.decode_iff.mp decoded).1,rest⟩
  · rintro ⟨c,out,options,decoded,rest⟩
    exact ⟨c,out,options,Uint8DecodeScan.decode_iff.mpr ⟨decoded,rfl⟩,rest⟩

def Writes (id : Nat) (le : Bool) (h : Bytes) (xs : List Nat) (cmd : Uint8Limit.Command)
    (k : Bytes) (r : Decoded) (t : Bytes) :=
  Points id le h 0 xs ∧ Ends (clear id cmd xs) h () k ∧
  Points id le k 0 (cmd.pre xs) ∧ Decoding cmd xs r k ∧ Ends (fill id 0 r.bytes) k () t ∧
  Points id le t 0 (cmd.post xs) ∧ Uint8Limit.Frame id xs.length h t

theorem writes_iff :
    Writes id le h xs cmd k r t ↔ Physical id le h xs cmd k r t := by
  rw [Writes,clear_iff,decoding_iff,AsyncMachine.relation,Flow.Linear.store_iff,fill_eq]
  exact ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩,
    fun p => ⟨p.pre,p.reset,p.ready,p.step,p.writes,p.post,p.outside⟩⟩

end

inductive Replay (id : Nat) (le : Bool) :
    Bytes → List Nat → List Uint8Limit.Command → Bytes → List Nat → Prop where
  | nil : Points id le h 0 xs → Replay id le h xs [] h xs
  | next : Writes id le h xs cmd k r t → Replay id le t (cmd.post xs) tail u ys →
      Replay id le h xs (cmd::tail) u ys

theorem replay_iff {id : Nat} :
    Replay id le h xs cmds t ys ↔ Uint8Limit.Execution id le h xs cmds t ys := by
  constructor
  · intro steps
    induction steps with
    | nil seen => exact .nil seen
    | next first _ ih => exact .next (writes_iff.mp first) ih
  · intro steps
    induction steps with
    | nil seen => exact .nil seen
    | next first _ ih => exact .next (writes_iff.mpr first) ih

end JsProof.JSCert.Registered.Uint8LimitMemory

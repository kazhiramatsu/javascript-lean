import Test262Uint8Decode

/-!
One loop iteration over a retained destination. A successful report and every observed byte must agree. The error-only branch additionally requires the prior image to remain unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Limit
open JsProof.Values JsProof.Objects JsProof.Objects.Uint8Text JsProof.Test262.Uint8Store
open JsProof.Objects.Buffers.Move JsProof.Objects.DataViews
open Uint8Decode (Request Called)

structure Command where
  input : Text
  handling : Text
  clear : Bool
  expected : Option (Report × List Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def Command.pre (cmd : Command) (xs : List Nat) :=
  if cmd.clear then List.replicate xs.length 0 else xs

def Command.request (cmd : Command) (xs : List Nat) : Request :=
  ⟨some (.full (cmd.pre xs)),cmd.input,some {second := .text cmd.handling},[]⟩

def Command.claim (cmd : Command) (xs : List Nat) : Claim :=
  match cmd.expected with
  | none => .thrown (some (cmd.pre xs))
  | some (report,bytes) => .result report bytes none

def Command.post (cmd : Command) (xs : List Nat) :=
  match cmd.expected with
  | none => cmd.pre xs
  | some (_,bytes) => bytes

def Command.probe (cmd : Command) (xs : List Nat) : Probe Request :=
  ⟨cmd.request xs,cmd.claim xs⟩

def Checked (cmd : Command) (xs : List Nat) :=
  ∃ out, Called (cmd.request xs) out ∧ Observed (cmd.claim xs) out

theorem checked_iff :
    passed Uint8Decode.run [cmd.probe xs] = true ↔ Checked cmd xs := by
  rw [passed_iff Uint8Decode.call_iff]
  exact ⟨fun ok => ok.each (.head _),fun ⟨_,step,result⟩ => .cons step result .nil⟩

theorem Command.pre_length (cmd : Command) (xs : List Nat) :
    (cmd.pre xs).length = xs.length := by
  rw [pre]
  split
  · exact List.length_replicate
  · rfl

theorem observed_image (cmd : Command) (xs : List Nat) (b : Target)
    (seen : Observed (cmd.claim xs) out) (done : Committed b r out) :
    cmd.post xs = (b.put r.bytes).view := by
  rw [Command.claim] at seen
  rw [Command.post]
  cases eq : cmd.expected with
  | none =>
    rw [eq] at seen
    generalize h : cmd.pre xs = bytes at seen ⊢
    cases done.finish <;> cases seen
    rfl
  | some pair =>
    obtain ⟨report,image⟩ := pair
    rw [eq] at seen
    cases done.finish <;> cases seen
    rfl

def Transfer (cmd : Command) (xs : List Nat) (r : Decoded) :=
  ∃ cfg out,
    Uint8Decode.Accepted (cmd.request xs) cfg ∧
    Uint8Decode.DecodedAs (cmd.request xs) cfg r ∧
    Committed (.full (cmd.pre xs)) r out ∧ Observed (cmd.claim xs) out ∧
    cmd.post xs = r.bytes ++ (cmd.pre xs).drop r.written

theorem Checked.transfer (ok : Checked cmd xs) : ∃ r, Transfer cmd xs r := by
  obtain ⟨out,⟨_,cfg,r,gate,run,result⟩,seen⟩ := ok
  change Uint8Decode.Delivered r (some (.full (cmd.pre xs))) out at result
  cases result with
  | stored done =>
    exact ⟨r,cfg,out,gate,run,done,seen,observed_image cmd xs _ seen done⟩

theorem Checked.length (ok : Checked cmd xs) : (cmd.post xs).length = xs.length := by
  obtain ⟨r,_,_,_,_,store,seen,_⟩ := ok.transfer
  rw [observed_image cmd xs _ seen store,store.unchanged.1]
  exact cmd.pre_length xs

end JsProof.Test262.Uint8Limit

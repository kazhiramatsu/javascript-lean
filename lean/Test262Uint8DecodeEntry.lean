import ObjectUint8DecodePrefix
import Test262Uint8Encode

/-!
Use the actual view offset and capacity and apply the option getter semantics. The admitted option programs leave the backing data intact. The trace in each request checks the order and number of getter calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Decode
open JsProof.Values JsProof.Objects JsProof.Objects.Uint8Text JsProof.Test262.Uint8Store
open Uint8Guard (Method Config)
open Uint8Encode (Memory Options)

structure Request where
  target : Option Target
  input : Text
  opts : Options := none
  log : List Nat := []
  deriving Repr, DecidableEq, Lean.ToExpr

def Request.method (q : Request) := if q.target.isSome then Method.setFromBase64 else .fromBase64

def Request.window (q : Request) := q.target.getD (.full [])
def Request.data (q : Request) := q.window.bytes

def Request.env (q : Request) : Uint8Guard.Realm Memory :=
  {Uint8Encode.realm q.opts q.data.length with
    slots := fun i => if i = 1 then q.target.map (fun b => b.window 8) else none}

def Request.view (q : Request) := q.target.map fun b =>
  TypedArrays.Witness.mk 1 (b.window 8) (.live b.bytes.length)

def Request.receiver (q : Request) : Objects.Value :=
  if q.target.isSome then Uint8Guard.target else .object 9

def Request.initial (q : Request) := Uint8Encode.initial q.method q.opts q.data

def Request.read (q : Request) :=
  Uint8Guard.prepare q.env q.method q.receiver (.primitive (.text q.input))
    (Uint8Encode.argument q.opts) q.initial

def Checked (q : Request) (out : Objects.Outcome Memory Uint8Guard.Ready) :=
  Uint8Guard.Prepared q.env q.method q.receiver (.primitive (.text q.input))
    (Uint8Encode.argument q.opts) q.initial out

theorem read_iff : q.read = some o ↔ Checked q o := Uint8Guard.prepare_iff ..

def setup (q : Request) : Option Config := do
  let (.normal ⟨c,w⟩,h) ← q.read | none
  if w = q.view ∧ h.extra = Memory.mk q.data q.log then some c else none

def Accepted (q : Request) (c : Config) :=
  ∃ h, Checked q (.normal ⟨c,q.view⟩,h) ∧ h.extra = Memory.mk q.data q.log

theorem setup_iff : setup q = some c ↔ Accepted q c := by
  rw [setup]
  constructor
  · intro done
    obtain ⟨⟨o,h⟩,enter,next⟩ := GeneratorMeta.unpack done
    cases o with
    | normal ready =>
      obtain ⟨cfg,w⟩ := ready
      change (if w = q.view ∧ h.extra = Memory.mk q.data q.log then some cfg else none) =
        some c at next
      split at next
      next good =>
        rw [good.1] at enter
        cases next
        exact ⟨h,read_iff.mp enter,good.2⟩
      next => cases next
    | _ => cases next
  · rintro ⟨h,ok,state⟩
    rw [read_iff.mpr ok]
    change (if q.view = q.view ∧ h.extra = Memory.mk q.data q.log then some c else none) =
      some c
    rw [ite_eq_left (And.intro rfl state)]

def mode (c : Config) : Base64.Tail :=
  match c.handling with
  | .loose => .loose
  | .strict => .strict
  | .stop => .stop

def cap : Option Target → Nat
  | none => 2^53-1
  | some b => b.view.length

def decoded (q : Request) (c : Config) :=
  Base64.decode (Uint8Encode.url c) (mode c) q.input (cap q.target)

def DecodedAs (q : Request) (c : Config) :=
  Base64.Decodes (Uint8Encode.url c) (mode c) q.input (cap q.target)

theorem decoded_iff : decoded q c = r ↔ DecodedAs q c r := Base64.decode_iff

theorem DecodedAs.bounded (run : DecodedAs q c r) : Bounded q.input.length (cap q.target) r :=
  Base64.Decodes.bounds run

end JsProof.Test262.Uint8Decode

import Test262Uint8Guard
import ObjectUint8Encode

/-!
Observable option reads shared by the Base64 entry points. The options object projects just the relevant own properties, in a realm without inherited alphabet, lastChunkHandling or omitPadding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Encode
open JsProof.Values JsProof.Objects JsProof.Objects.Uint8Text
open Uint8Guard (Method Config Hook key)

/-- None of these option values may undergo ToString. The object
alternatives have distinct identities. The only byte mutation here is an
explicit write in an accessor body. -/
inductive Field where
  | missing
  | text (s : Text)
  | flag (value : Bool)
  | num (value : Nat)
  | wrapper (s : Text)
  | poison
  | getter (value : Text) (write : Option Nat := none)
  deriving Repr, DecidableEq, Lean.ToExpr

def Field.value : Field → Objects.Value
  | .text s | .getter s _ => .primitive (.text s)
  | .num v => .primitive (.number (.ofNat v))
  | .flag b => .primitive (.flag b)
  | .wrapper _ => .object 7
  | .poison => Uint8Guard.badString
  | .missing => .undef

def Field.property (k : Key) (id : Nat) (p : Field) : List (Key × Descriptor) :=
  match p with
  | .missing => []
  | .getter .. => [(k,.accessor (some id) none false false)]
  | _ => [(k,.fresh p.value)]

structure Fields where
  alphabet : Field := .missing
  second : Field := .missing
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Options := Option Fields

def argument (q : Options) : Objects.Value :=
  match q with
  | none => .undef
  | some _ => .object 0

def descriptor (m : Method) (q : Fields) : Object :=
  {properties := q.alphabet.property (key "alphabet") 2 ++
    q.second.property (Uint8Guard.last m) 3}

structure Memory where
  data : List Nat
  log : List Nat
  deriving Repr, DecidableEq, Lean.ToExpr

def initial (m : Method) (q : Options) (xs : List Nat) : Heap Memory :=
  ⟨[descriptor m (q.getD {}),{},{},{},Uint8Guard.argument,{},{},{}],⟨xs,[]⟩⟩

def written (v : Field) (xs : List Nat) : List Nat :=
  match v,xs with
  | .getter _ (some x),_::tail => x::tail
  | _,_ => xs

def invoke (q : Fields) : Calls Memory := fun fn recv args h =>
  let s := {h.extra with log := h.extra.log ++ [fn]}
  let k := {h with extra := s}
  if recv = .object 0 ∧ args = [] ∧ (fn = 2 ∨ fn = 3) then
    let v := if fn = 2 then q.alphabet else q.second
    (.normal v.value,{k with extra := {s with data := written v s.data}})
  else (.throwValue Uint8Guard.bomb,k)

def realm (q : Options) (n : Nat) : Uint8Guard.Realm Memory := {
  slots := fun i => if i = 1 then some ⟨.uint8,8,0,some n⟩ else none
  observe := fun h i => if i = 8 then .live h.extra.data.length else .detached
  call := invoke (q.getD {})
  fuel := 1
}

def enter (m : Method) (q : Options) (xs : List Nat) (input : Objects.Value) :=
  Uint8Guard.prepare (realm q xs.length) m Uint8Guard.target input
    (argument q) (initial m q xs)

def Entry (m : Method) (q : Options) (xs : List Nat) (input : Objects.Value) :=
  Uint8Guard.Prepared (realm q xs.length) m Uint8Guard.target input
    (argument q) (initial m q xs)

theorem enter_iff :
    enter m q xs input = some out ↔ Entry m q xs input out :=
  Uint8Guard.prepare_iff ..

theorem receiver (q : Options) (n : Nat) :
    Uint8Guard.brand (realm q n).slots Uint8Guard.target = true := rfl

theorem no_to_string (m : Method) (v : Field) (bad : v = .poison ∨ ∃ s, v = .wrapper s)
    (has : m.base64 = true) (xs : List Nat) (input : Text) :
    let opts := some (Fields.mk v .missing)
    enter m opts xs (.primitive (.text input)) = some (.typeError,initial m opts xs) := by
  rcases bad with rfl | ⟨_,rfl⟩ <;> cases m <;> first | rfl | cases has

theorem write_called (s : Text) (x y : Nat) (xs : List Nat) :
    let q := Fields.mk (.getter s (some y)) .missing
    let h := initial .toBase64 (some q) (x::xs)
    Get (invoke q) h 0 (key "alphabet") (.object 0) 1
      (.normal (.primitive (.text s)),{h with extra := Memory.mk (y::xs) [2]}) :=
  get_iff.mpr rfl

end JsProof.Test262.Uint8Encode

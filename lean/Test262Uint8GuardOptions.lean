import Test262Uint8GuardMethod
import Test262GeneratorMetaSyntax

/-!
GetOptionsObject projects omitted options to the two missing fields of an empty null-prototype object. Object options execute through ordinary Get, preserving the receiver, exceptional result and heap at each read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Guard
open JsProof.Values JsProof.Objects

inductive Alphabet where
  | standard | url
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Handling where
  | loose | strict | stop
  deriving Repr, DecidableEq, Lean.ToExpr

structure Config where
  alphabet : Alphabet := .standard
  handling : Handling := .loose
  omitPadding : Bool := false
  deriving Repr, DecidableEq, Lean.ToExpr

def key (s : String) := Key.string (BufferSlots.Read.ascii s)

def wordValue (s : String) := Objects.Value.primitive (.text (BufferSlots.Read.ascii s))

def alphabet (x : Objects.Value) : Option Alphabet :=
  if x = .undef ∨ x = wordValue "base64" then some .standard
  else if x = wordValue "base64url" then some .url else none

def handling (x : Objects.Value) : Option Handling :=
  if x = .undef ∨ x = wordValue "loose" then some .loose
  else if x = wordValue "strict" then some .strict
  else if x = wordValue "stop-before-partial" then some .stop else none

def truth : Objects.Value → Bool
  | .primitive v => v.truth
  | .object _ | .symbol _ => true

def last (m : Method) :=
  key (if m.decoding then "lastChunkHandling" else "omitPadding")

def finish (m : Method) (a : Alphabet) :
    Objects.Completion Objects.Value → Objects.Completion Config
  | .throwValue v => .throwValue v
  | .typeError => .typeError
  | .normal v =>
    if m.decoding then
      match handling v with
      | some h => .normal ⟨a,h,false⟩
      | none => .typeError
    else .normal ⟨a,.loose,truth v⟩

def next : Objects.Completion Objects.Value → Except (Objects.Completion Config) Alphabet
  | .throwValue v => .error (.throwValue v)
  | .typeError => .error .typeError
  | .normal v => match alphabet v with
    | none => .error .typeError
    | some a => .ok a

def objectOptions (m : Method) (call : Calls S) (fuel i : Nat) (h : Heap S) :
    Option (Objects.Outcome S Config) := do
  let (r,h') ← get call h i (key "alphabet") (.object i) fuel
  match next r with
  | .error bad => pure (bad,h')
  | .ok a =>
    let (v,t) ← get call h' i (last m) (.object i) fuel
    pure (finish m a v,t)

def options (m : Method) (call : Calls S) (fuel : Nat) (v : Objects.Value) (h : Heap S) :
    Option (Objects.Outcome S Config) :=
  if m.base64 then
    match v with
    | .primitive .undef => some (.normal {},h)
    | .object i => objectOptions m call fuel i h
    | _ => some (.typeError,h)
  else some (.normal {},h)

inductive Reads (m : Method) (call : Calls S) (fuel i : Nat) (h : Heap S) :
    Objects.Outcome S Config → Prop where
  | abrupt : Get call h i (key "alphabet") (.object i) fuel (v,h') →
      next v = .error e → Reads m call fuel i h (e,h')
  | both : Get call h i (key "alphabet") (.object i) fuel (v,h') →
      next v = .ok a → Get call h' i (last m) (.object i) fuel (w,t) →
      Reads m call fuel i h (finish m a w,t)

theorem objectOptions_iff : objectOptions m call fuel i h = some out ↔
    Reads m call fuel i h out := by
  rw [objectOptions]
  constructor
  · intro ok
    obtain ⟨⟨v,h'⟩,read,after⟩ := GeneratorMeta.unpack ok
    change (match next v with
      | .error bad => some (bad,h')
      | .ok a => (get call h' i (last m) (.object i) fuel).bind
        fun pair => some (finish m a pair.1,pair.2)) = some out at after
    cases start : next v with
    | error e =>
      rw [start] at after
      cases after
      exact .abrupt (get_iff.mpr read) start
    | ok a =>
      rw [start] at after
      obtain ⟨⟨w,t⟩,final,done⟩ := GeneratorMeta.unpack after
      cases done
      exact .both (get_iff.mpr read) start (get_iff.mpr final)
  · intro ok
    cases ok with
    | abrupt first bad => simp only [get_iff.mp first,bind,Option.bind,bad]; rfl
    | both first yes second =>
      simp only [get_iff.mp first,bind,Option.bind,yes,get_iff.mp second]; rfl

end JsProof.Test262.Uint8Guard

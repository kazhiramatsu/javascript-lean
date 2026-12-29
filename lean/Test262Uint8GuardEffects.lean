import Test262Uint8GuardGate

/-!
Two deliberately different times of detachment. The getter runs even on an already detached Uint8Array. A non-string input causes an earlier error and suppresses all conversion calls and options reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Guard
open JsProof.Values JsProof.Objects

inductive Hook where
  | absent | poison | observe | detach
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Event where
  | detached
  | called (id : Nat) (receiver : Objects.Value) (args : List Objects.Value)
  deriving Repr, DecidableEq, Lean.ToExpr

structure State where
  buffer : Buffers.Slots
  trace : List Event
  deriving Repr, DecidableEq, Lean.ToExpr

def State.detach (s : State) : Option State :=
  s.buffer.detach.map fun b => ⟨b,s.trace ++ [.detached]⟩

def optionObject (hook : Hook) : Object :=
  let a := (key "alphabet",Descriptor.accessor (some 2) none false false)
  let z := (key "lastChunkHandling",Descriptor.accessor (some 3) none false false)
  {properties := match hook with
    | .absent => []
    | .poison => [a,z]
    | .observe | .detach => [a]}

def argument : Object := {properties := [(key "toString",.fresh (.object 5))]}

def target := Objects.Value.object 1
def badString := Objects.Value.object 4
def bomb := Objects.Value.object 6
def optionArg : Hook → Objects.Value
  | .absent => .undef
  | _ => .object 0

def fresh (n : Nat) (hook : Hook) : Heap State :=
  ⟨[optionObject hook,{},{},{},argument,{},{}],⟨.array n none,[]⟩⟩

def call (hook : Hook) : Calls State := fun fn recv args h =>
  let changed := {h.extra with trace := h.extra.trace ++ [.called fn recv args]}
  let k := {h with extra := changed}
  if fn = 2 then
    match hook with
    | .observe => (.normal (wordValue "base64"),k)
    | .detach =>
      match changed.detach with
      | none => (.typeError,k)
      | some final => (.normal (wordValue "base64"),{k with extra := final})
    | .absent | .poison => (.throwValue bomb,k)
  else (.throwValue bomb,k)

def realm (n : Nat) (hook : Hook) : Realm State := {
  slots := fun id => if id = 1 then some (Buffers.Move.arrayView 7 n none) else none
  observe := fun h id =>
    if id = 7 then
      match h.extra.buffer with
      | .array length _ => .live length
      | _ => .detached
    else .detached
  call := call hook
  fuel := 1
}

def closed (n : Nat) (hook : Hook) (log : List Event) :=
  {(fresh n hook) with extra := State.mk (.detached none) log}

def access := Event.called 2 (.object 0) []

theorem invokes (n : Nat) :
    Get (call .detach) (fresh n .detach) 0 (key "alphabet") (.object 0) 1
      (.normal (wordValue "base64"),closed n .detach [access,.detached]) :=
  get_iff.mpr rfl

theorem first_abrupt (n : Nat) :
    Get (call .poison) (fresh n .poison) 0 (key "alphabet") (.object 0) 1
      (.throwValue bomb,{fresh n .poison with extra := State.mk (.array n none) [access]}) :=
  get_iff.mpr rfl

theorem detach_now (n : Nat) (hook : Hook) :
    (fresh n hook).extra.detach =
      some (closed n hook [.detached]).extra := rfl

theorem brand_kept (n : Nat) (hook : Hook) :
    brand (realm n hook).slots target = true := rfl

theorem disallowed (n : Nat) (hook : Hook) (log : List Event) :
    TypedArrays.validate (realm n hook).slots ((realm n hook).observe (closed n hook log))
      target = .typeError := rfl

def Method.argument (m : Method) (s : Text) : Objects.Value :=
  if m.decoding then .primitive (.text s) else .undef

theorem no_string_or_options (m : Method) (decoding : m.decoding = true)
    (n : Nat) (hook : Hook) (recv : Objects.Value) :
    prepare (realm n hook) m recv badString (optionArg hook) (fresh n hook) =
      some (.typeError,fresh n hook) :=
  no_coercion _ _ _ _ _ _ decoding rfl

theorem already_detached (m : Method) (member : m.factory = false)
    (n : Nat) (s : Text) :
    prepare (realm n .absent) m target (m.argument s) .undef
      (closed n .absent [.detached]) = some (.typeError,closed n .absent [.detached]) := by
  refine after_detach _ _ _ _ _ _ member ?_ (c := {}) ?_ (disallowed _ _ _)
  · rw [accepts,brand_kept,Bool.or_true,Method.argument]; cases m.decoding <;> rfl
  · cases m <;> rfl

theorem detaching_getter (m : Method) (member : m.factory = false)
    (withOptions : m.base64 = true) (n : Nat) (s : Text) :
    prepare (realm n .detach) m target (m.argument s) (.object 0) (fresh n .detach) =
      some (.typeError,closed n .detach [access,.detached]) := by
  refine after_detach _ _ _ _ _ _ member ?_ (c := {}) ?_ (disallowed _ _ _)
  · rw [accepts,brand_kept,Bool.or_true,Method.argument]; cases m.decoding <;> rfl
  · cases m <;> first | rfl | cases withOptions

theorem observes_detached (m : Method) (member : m.factory = false)
    (withOptions : m.base64 = true) (n : Nat) (s : Text) :
    prepare (realm n .observe) m target (m.argument s) (.object 0)
      (closed n .observe [.detached]) =
      some (.typeError,closed n .observe [.detached,access]) := by
  refine after_detach _ _ _ _ _ _ member ?_ (c := {}) ?_ (disallowed _ _ _)
  · rw [accepts,brand_kept,Bool.or_true,Method.argument]; cases m.decoding <;> rfl
  · cases m <;> first | rfl | cases withOptions

end JsProof.Test262.Uint8Guard

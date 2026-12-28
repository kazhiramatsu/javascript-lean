import ObjectRegExpMatchAll

/-! ECMA-262 (2025) §§22.2.3.2–3. Only the RegExp constructor path
with a supplied flags string is used here. Allocate an object whose
lastIndex is initially undefined. Convert the pattern before validating
the flags. Initialization writes +0 only after a recognized pattern
and flags pair. Unsupported syntax cannot become a TypeError. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpConstructor
open Values (Text)
open Outcome (after Follows)
open RegExpMatchAll (Matcher)
open RegExpExec (lastKey)

structure Ops (S : Type) where
  strings : Strings.Ops S
  ctor : ObjectId
  proto : ObjectId
  getter : Calls S
  setter : Calls S
  fuel : Nat
  original : ObjectId → Option Text
  accepts : Text → Text → Bool

variable {S : Type}

def raw (proto : ObjectId) : Object :=
  {prototype := some proto,properties := [(lastKey,.data .undef true false false)]}

theorem raw_index (proto : ObjectId) :
    (raw proto).own lastKey = some (.data .undef true false false) := rfl

def zero : Value := .primitive (.number .posZero)

def ready (j : ObjectId) (p f : Text) : Matcher := ⟨j,some p,some f⟩

def write (ops : Ops S) (j : ObjectId) (p f : Text) (h : Heap S) :
    Option (Outcome S Matcher) :=
  if ops.accepts p f then
    after (Objects.set ops.setter h j lastKey zero (.object j) ops.fuel)
      fun ok t => some (if ok then (.normal (ready j p f),t) else (.typeError,t))
  else none

def Written (ops : Ops S) (j : ObjectId) (p f : Text) (h : Heap S) (out : Outcome S Matcher) :=
  ops.accepts p f = true ∧
  Follows (Objects.Set ops.setter h j lastKey zero (.object j) ops.fuel)
    (fun ok t result =>
      (if ok then (Completion.normal (ready j p f),t) else (.typeError,t)) = result) out

def convert (ops : Ops S) (h : Heap S) (p : Value) :=
  if p = .undef then some (Completion.normal ([] : Text),h)
  else Strings.toText ops.strings h p

def Converted (ops : Ops S) (h : Heap S) (p : Value) (out : Outcome S Text) :=
  if p = .undef then (Completion.normal ([] : Text),h) = out
  else Strings.Coerced ops.strings h p .string ops.strings.codec.asText out

def initPattern (ops : Ops S) (h : Heap S) (j : ObjectId) (p : Value) (f : Text) :=
  after (convert ops h p) fun source t =>
    after (Strings.toText ops.strings t (.primitive (.text f))) (write ops j source)

def Initialized (ops : Ops S) (h : Heap S) (j : ObjectId) (p : Value) (f : Text) :=
  Follows (Converted ops h p) fun source t =>
    Follows (Strings.Coerced ops.strings t (.primitive (.text f)) .string ops.strings.codec.asText)
      (Written ops j source)

variable {ops : Ops S} {h : Heap S} {j : ObjectId} {f : Text}

theorem write_iff : write ops j source f h = some out ↔ Written ops j source f h out := by
  rw [write,Written]
  split
  next ok =>
    rw [and_iff_right ok]
    exact Outcome.after_iff (fun _ => set_iff.symm) (fun _ _ => ⟨Option.some.inj,congrArg some⟩)
  next no =>
    constructor
    · intro hit;cases hit
    · intro hit;exact False.elim (no hit.1)

theorem convert_iff : convert ops h p = some out ↔ Converted ops h p out := by
  rw [convert,Converted]
  split
  · exact ⟨Option.some.inj,congrArg some⟩
  · exact Strings.coerce_iff

theorem initialize_iff : initPattern ops h j p f = some out ↔ Initialized ops h j p f out :=
  Outcome.after_iff (fun _ => convert_iff) fun _ _ =>
    Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ => write_iff

theorem pattern_error (bad : convert ops h p = some (.throwValue e,t))
    (j : ObjectId) (f : Text) : Initialized ops h j p f (.throwValue e,t) :=
  .thrown (convert_iff.mp bad)

end JsProof.Objects.RegExpConstructor

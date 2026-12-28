import ObjectRegExpConstruct

/-! ECMA-262 (2025) §22.2.4.1, steps 1–6 for an object argument.
The caller performs allocation only after Prepare. IsRegExp always
runs first, and can itself invoke an effectful getter. Constructor
identity matters only for calls without an explicit flag override. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpDispatch
open Values (Text)
open RegExpConstructor (Ops select Selected select_iff)
open Outcome (after Then Follows)
open SpeciesConstructor (ctorKey)

inductive Mode where
  | call | construct
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Choice where
  | reuse (id : ObjectId)
  | prepare (pattern flags : Value)
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Slots := ObjectId → Option Text
variable {S : Type}

def text (s : Text) := Value.primitive (.text s)

def finish (ops : Ops S) (slots : Slots) (i : ObjectId) (rx : Bool) (f p : Value)
    (h : Heap S) : Option (Outcome S Choice) :=
  if f ≠ .undef then some (.normal (.prepare p f),h)
  else if (ops.original i).isSome then do
    let codes ← slots i
    return (.normal (.prepare p (text codes)),h)
  else if rx then
    after (get ops.getter h i Strings.Protocol.flags (.object i) ops.fuel)
      fun v t => some (.normal (.prepare p v),t)
  else some (.normal (.prepare p .undef),h)

def Finished (ops : Ops S) (slots : Slots) (i : ObjectId) (rx : Bool) (f p : Value)
    (h : Heap S) (out : Outcome S Choice) :=
  if f ≠ .undef then (Completion.normal (Choice.prepare p f),h) = out
  else if (ops.original i).isSome then
    ∃ codes, slots i = some codes ∧ (Completion.normal (Choice.prepare p (text codes)),h) = out
  else if rx then
    Follows (Get ops.getter h i Strings.Protocol.flags (.object i) ops.fuel)
      (fun v t result => (Completion.normal (Choice.prepare p v),t) = result) out
  else (Completion.normal (Choice.prepare p .undef),h) = out

def copy (ops : Ops S) (slots : Slots) (i : ObjectId) (rx : Bool) (f : Value)
    (h : Heap S) := after (select ops i rx h) (finish ops slots i rx f)

def Copied (ops : Ops S) (slots : Slots) (i : ObjectId) (rx : Bool) (f : Value)
    (h : Heap S) := Follows (Selected ops i rx h) (Finished ops slots i rx f)

def choose (ops : Ops S) (slots : Slots) (i : ObjectId) (f : Value) (v : Value) (h : Heap S) :=
  if v = .object ops.ctor then some (Completion.normal (Choice.reuse i),h)
  else copy ops slots i true f h

def Chosen (ops : Ops S) (slots : Slots) (i : ObjectId) (f : Value)
    (v : Value) (h : Heap S) (out : Outcome S Choice) :=
  if v = .object ops.ctor then (Completion.normal (Choice.reuse i),h) = out
  else Copied ops slots i true f h out

def gate (ops : Ops S) (slots : Slots) (m : Mode) (i : ObjectId)
    (f : Value) (rx : Bool) (h : Heap S) :=
  if m = .call ∧ rx = true ∧ f = .undef then
    after (get ops.getter h i ctorKey (.object i) ops.fuel) (choose ops slots i f)
  else copy ops slots i rx f h

def Gated (ops : Ops S) (slots : Slots) (m : Mode) (i : ObjectId)
    (f : Value) (rx : Bool) (h : Heap S) (out : Outcome S Choice) :=
  if m = .call ∧ rx = true ∧ f = .undef then
    Follows (Get ops.getter h i ctorKey (.object i) ops.fuel) (Chosen ops slots i f) out
  else Copied ops slots i rx f h out

def run (ops : Ops S) (slots : Slots) (m : Mode) (h : Heap S) (i : ObjectId) (f : Value) :=
  after (ops.strings.isRegExp h (.object i)) (gate ops slots m i f)

def Ran (ops : Ops S) (slots : Slots) (m : Mode) (h : Heap S) (i : ObjectId) (f : Value) :=
  Then (ops.strings.isRegExp h (.object i)) (Gated ops slots m i f)

variable {ops : Ops S} {slots : Slots} {m : Mode} {i : ObjectId} {h : Heap S}

theorem finish_iff : finish ops slots i rx f p h = some out ↔ Finished ops slots i rx f p h out := by
  rw [finish,Finished]
  split
  · exact ⟨Option.some.inj,congrArg some⟩
  split
  · constructor
    · intro ok
      obtain ⟨c,flag,done⟩ := Assign.bind_some_iff.mp ok
      exact ⟨c,flag,Option.some.inj done⟩
    · rintro ⟨c,flag,done⟩
      rw [flag]
      exact congrArg some done
  split
  · exact Outcome.after_iff (fun _ => get_iff.symm) (fun _ _ => ⟨Option.some.inj,congrArg some⟩)
  · exact ⟨Option.some.inj,congrArg some⟩

theorem copy_iff : copy ops slots i rx f h = some out ↔ Copied ops slots i rx f h out :=
  Outcome.after_iff (fun _ => select_iff) fun _ _ => finish_iff

theorem choose_iff : choose ops slots i f v h = some out ↔ Chosen ops slots i f v h out := by
  rw [choose,Chosen]
  split
  · exact ⟨Option.some.inj,congrArg some⟩
  · exact copy_iff

theorem gate_iff : gate ops slots m i f rx h = some out ↔ Gated ops slots m i f rx h out := by
  rw [gate,Gated]
  split
  · exact Outcome.after_iff (fun _ => get_iff.symm) fun _ _ => choose_iff
  · exact copy_iff

theorem run_iff : run ops slots m h i f = some out ↔ Ran ops slots m h i f out :=
  Outcome.then_iff fun _ _ => gate_iff

theorem unique (a : Ran ops slots m h i f x) (b : Ran ops slots m h i f y) :
    x = y := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

end JsProof.Objects.RegExpDispatch

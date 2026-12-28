import ObjectRegExpRejected

/-! ECMA-262 (2025) §§22.2.3.2–4 and 22.2.4.1. Primitive or
non-branded, non-RegExp-like arguments. With an intrinsic constructor
the call and construction routes coincide here. Preserve the exact
completion and heap through IsRegExp, prototype resolution, allocation,
the two conversions and validation. Only a positive violation can raise
a syntax error. Missing recognition of an input stays unsupported. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpInputs
open Values (Text)
open RegExpConstructor (Ops protoKey raw convert Converted convert_iff write Written write_iff)
open RegExpMatchAll (Matcher)
open RegExpFault (diagnose Rejects rejected fault)
open Outcome (after Follows Then)
variable {S : Type}

def finish (ops : Ops S) (proto i : ObjectId) (s f : Text) (h : Heap S) :
    Option (Outcome S Matcher) :=
  match diagnose s f with
  | some _ =>
    let (j,t) := h.allocate (fault proto)
    some (.throwValue (.object j),t)
  | none => write ops i s f h

inductive Finished (ops : Ops S) (proto i : ObjectId) (s f : Text) (h : Heap S) :
    Outcome S Matcher → Prop where
  | syntaxError : diagnose s f = some c → Rejects s f →
      h.allocate (fault proto) = (j,t) → h.node j = none → t.node j = some (fault proto) →
      (∀ k o, h.node k = some o → t.node k = some o) →
      Finished ops proto i s f h (.throwValue (.object j),t)
  | written : diagnose s f = none → Written ops i s f h out → Finished ops proto i s f h out

def init (ops : Ops S) (proto i : ObjectId) (p f : Value) (h : Heap S) :=
  after (convert ops h p) fun s t => after (convert ops t f) (finish ops proto i s)

def Initialized (ops : Ops S) (proto i : ObjectId) (p f : Value) (h : Heap S) :=
  Follows (Converted ops h p) fun s t =>
    Follows (Converted ops t f) (Finished ops proto i s)

def allocate (ops : Ops S) (proto : ObjectId) (p f v : Value) (h : Heap S) :
    Option (Outcome S Matcher) :=
  if v = .object ops.proto then
    let (i,t) := h.allocate (raw ops.proto)
    init ops proto i p f t
  else none

def Allocated (ops : Ops S) (proto : ObjectId) (p f v : Value) (h : Heap S) (out : Outcome S Matcher) :=
  let (i,t) := h.allocate (raw ops.proto)
  v = Value.object ops.proto ∧ h.node i = none ∧ t.node i = some (raw ops.proto) ∧
    Initialized ops proto i p f t out

def unbranded (ops : Ops S) : Value → Bool
  | .object i => (ops.original i).isNone
  | _ => true

def allowed (ops : Ops S) (p : Value) (b : Bool) := !b && unbranded ops p

def run (ops : Ops S) (proto : ObjectId) (p f : Value) (h : Heap S) :=
  after (ops.strings.isRegExp h p) fun b t =>
    if allowed ops p b then
      after (get ops.getter t ops.ctor protoKey (.object ops.ctor) ops.fuel)
        (allocate ops proto p f)
    else none

def Ran (ops : Ops S) (proto : ObjectId) (p f : Value) (h : Heap S) :=
  Then (ops.strings.isRegExp h p) fun b t out =>
    allowed ops p b = true ∧
    Follows (Get ops.getter t ops.ctor protoKey (.object ops.ctor) ops.fuel)
      (Allocated ops proto p f) out

variable {ops : Ops S} {h : Heap S} {proto i : ObjectId} {p f : Value}

theorem finish_iff : finish ops proto i s flags h = some out ↔ Finished ops proto i s flags h out := by
  constructor
  · intro ok
    unfold finish at ok
    split at ok
    next c why =>
      cases ok
      exact .syntaxError why (rejected why) rfl (h.allocate_fresh (fault proto)) (h.node_allocate (fault proto))
        (fun _ _ old => Heap.allocate_preserves old (fault proto))
    next no => exact .written no (RegExpConstructor.write_iff.mp ok)
  · intro hit
    cases hit with
    | syntaxError why _ installed =>
      rw [finish,why,installed]
    | written why done => rw [finish,why];exact RegExpConstructor.write_iff.mpr done

theorem init_iff : init ops proto i p f h = some out ↔ Initialized ops proto i p f h out :=
  Outcome.after_iff (fun _ => convert_iff) fun _ _ =>
    Outcome.after_iff (fun _ => convert_iff) fun _ _ => finish_iff

theorem allocate_iff :
    allocate ops proto p f v h = some out ↔ Allocated ops proto p f v h out := by
  rw [allocate]
  split
  next found =>
    exact ⟨fun hit => ⟨found,h.allocate_fresh (raw ops.proto),h.node_allocate (raw ops.proto),init_iff.mp hit⟩,
      fun hit => init_iff.mpr hit.2.2.2⟩
  next no =>
    constructor
    · intro hit;cases hit
    · intro hit;exact False.elim (no hit.1)

theorem run_iff : run ops proto p f h = some out ↔ Ran ops proto p f h out := by
  apply Outcome.then_iff
  intro b t
  split
  next ok =>
    rw [and_iff_right ok]
    exact Outcome.after_iff (fun _ => get_iff.symm) fun _ _ => allocate_iff
  next no =>
    constructor
    · intro hit;cases hit
    · intro hit;exact False.elim (no hit.1)

theorem unique (a : Ran ops proto p f h x) (b : Ran ops proto p f h y) : x = y :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

end JsProof.Objects.RegExpInputs

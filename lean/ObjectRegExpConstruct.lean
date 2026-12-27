import ObjectRegExpInitialize

/-! ECMA-262 (2025) §22.2.4.1 with a supplied flags string and a
non-undefined NewTarget. IsRegExp always runs, even for branded
receivers. The internal source of a branded receiver wins over any
user-facing source property, independently of the @@match value. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpConstructor
open Values (Text)
open Outcome (after Follows Then)
open RegExpMatchAll (Matcher)

def sourceKey := Key.string [115,111,117,114,99,101]
def protoKey := Key.string [112,114,111,116,111,116,121,112,101]

variable {S : Type}

def alloc (ops : Ops S) (p : Value) (f : Text) (v : Value) (h : Heap S) :
    Option (Outcome S Matcher) :=
  if v = .object ops.proto then
    let (j,t) := h.allocate (raw ops.proto)
    initPattern ops t j p f
  else none

def Allocated (ops : Ops S) (p : Value) (f : Text) (v : Value) (h : Heap S) (out : Outcome S Matcher) :=
  let pair := h.allocate (raw ops.proto)
  v = .object ops.proto ∧ h.node pair.1 = none ∧ pair.2.node pair.1 = some (raw ops.proto) ∧
    Initialized ops pair.2 pair.1 p f out

def construct (ops : Ops S) (f : Text) (p : Value) (h : Heap S) :=
  after (get ops.getter h ops.ctor protoKey (.object ops.ctor) ops.fuel) (alloc ops p f)

def Constructed (ops : Ops S) (f : Text) (p : Value) (h : Heap S) :=
  Follows (Get ops.getter h ops.ctor protoKey (.object ops.ctor) ops.fuel) (Allocated ops p f)

def select (ops : Ops S) (i : ObjectId) (matchValue : Bool) (h : Heap S) :=
  match ops.original i with
  | some source => some (Completion.normal (Value.primitive (.text source)),h)
  | none =>
    if matchValue then get ops.getter h i sourceKey (.object i) ops.fuel
    else some (.normal (.object i),h)

def Selected (ops : Ops S) (i : ObjectId) (matchValue : Bool) (h : Heap S) (out : Outcome S Value) :=
  match ops.original i with
  | some source => (Completion.normal (Value.primitive (.text source)),h) = out
  | none =>
    if matchValue then Get ops.getter h i sourceKey (.object i) ops.fuel out
    else (Completion.normal (Value.object i),h) = out

def run (ops : Ops S) (h : Heap S) (i : ObjectId) (f : Text) :=
  after (ops.strings.isRegExp h (.object i)) fun isRx t =>
    after (select ops i isRx t) (construct ops f)

def Built (ops : Ops S) (h : Heap S) (i : ObjectId) (f : Text) :=
  Then (ops.strings.isRegExp h (.object i)) fun isRx t =>
    Follows (Selected ops i isRx t) (Constructed ops f)

variable {ops : Ops S} {h : Heap S} {i : ObjectId} {f : Text}

theorem alloc_iff : alloc ops p f v h = some out ↔ Allocated ops p f v h out := by
  rw [alloc]
  split
  next found =>
    exact ⟨fun ok => ⟨found,h.allocate_fresh _,h.node_allocate _,initialize_iff.mp ok⟩,
      fun ok => initialize_iff.mpr ok.2.2.2⟩
  next no =>
    constructor
    · intro hit;cases hit
    · intro hit;exact False.elim (no hit.1)

theorem construct_iff : construct ops f p h = some out ↔ Constructed ops f p h out :=
  Outcome.after_iff (fun _ => get_iff.symm) fun _ _ => alloc_iff

theorem select_iff : select ops i matched h = some out ↔ Selected ops i matched h out := by
  rw [select,Selected]
  cases ops.original i with
  | some => exact ⟨Option.some.inj,congrArg some⟩
  | none =>
    cases matched
    · exact ⟨Option.some.inj,congrArg some⟩
    · exact get_iff.symm

theorem run_iff : run ops h i f = some out ↔ Built ops h i f out :=
  Outcome.then_iff fun _ _ =>
    Outcome.after_iff (fun _ => select_iff) fun _ _ => construct_iff

theorem branded (slot : ops.original i = some s) (b : Bool) (h : Heap S) :
    Selected ops i b h (.normal (.primitive (.text s)),h) := by rw [Selected,slot]

theorem queried (bad : ops.strings.isRegExp h (.object i) = some (.throwValue e,t))
    (f : Text) : Built ops h i f (.throwValue e,t) := .thrown bad

end JsProof.Objects.RegExpConstructor

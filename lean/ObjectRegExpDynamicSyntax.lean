import ObjectRegExpRejected

/-! Direct eval of closed regexp literals with a proved early error.
A denied host policy leaves the case outside this relation. A reason
must be supplied independently of the host's dynamic parser. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpDynamicSyntax
open Values (Text)

variable {S : Type} {allow bad : Text → Bool} {s : Text}
  {h t : Heap S} {proto i : ObjectId} {reason : Text → Prop}

def evaluate (allow bad : Text → Bool) (s : Text) (proto : ObjectId) (h : Heap S) :
    Option (Outcome S Value) :=
  if allow s && bad s then
    let (i,t) := h.allocate (RegExpFault.fault proto)
    some (.throwValue (.object i),t)
  else none

structure Raised (allow : Text → Bool) (reason : Text → Prop) (s : Text) (proto : ObjectId)
    (h : Heap S) (i : ObjectId) (t : Heap S) : Prop where
  permission : allow s = true
  invalid : reason s
  allocated : h.allocate (RegExpFault.fault proto) = (i,t)
  novel : h.node i = none
  shape : t.node i = some (RegExpFault.fault proto)
  frame : ∀ j o, h.node j = some o → t.node j = some o
  state : t.extra = h.extra

theorem raises (yes : allow s = true) (cause : reason s) (proto : ObjectId) (h : Heap S) :
    Raised allow reason s proto h h.nodes.length (h.allocate (RegExpFault.fault proto)).2 :=
  ⟨yes,cause,rfl,h.allocate_fresh (RegExpFault.fault proto),
   h.node_allocate (RegExpFault.fault proto),fun _ _ old => Heap.allocate_preserves old _,rfl⟩

theorem evaluate_iff (proof : ∀ source, bad source = true ↔ reason source) :
    evaluate allow bad s proto h = some (.throwValue (.object i),t) ↔
      Raised allow reason s proto h i t := by
  constructor
  · intro hit
    unfold evaluate at hit
    split at hit
    next ok =>
      obtain ⟨yes,cause⟩ := Bool.and_eq_true_iff.mp ok
      cases hit
      exact raises yes ((proof _).mp cause) _ _
    next => cases hit
  · intro ok
    rw [evaluate,ite_eq_left (Bool.and_eq_true_iff.mpr
      ⟨ok.permission,(proof _).mpr ok.invalid⟩),ok.allocated]

theorem denied (no : allow s = false) (bad : Text → Bool) (h : Heap S) :
    evaluate allow bad s proto h = none := by rw [evaluate,no];rfl

end JsProof.Objects.RegExpDynamicSyntax

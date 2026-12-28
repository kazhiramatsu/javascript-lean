import ObjectRegExpLine

/-! PerformEval in InputElementRegExp context. A denied host request,
an unclassified token and a syntax failure are three distinct cases.
The last allocates a fresh SyntaxError without evaluating any Script
body or materializing a RegExp instance. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpLine
open Values (Text)
variable {S : Type} {h : Heap S}

inductive Gate where
  | denied
  | unknown
  | rejected (mode : Mode) (unit : Nat)

def permission (allow : Text → Bool) (s : Text) :=
  if allow s then
    match classify s with
    | none => Gate.unknown
    | some (m,c) => Gate.rejected m c
  else Gate.denied

theorem permission_iff : permission allow s = .rejected m c ↔
    allow s = true ∧ Rejected s m c := by
  rw [permission,← classify_iff]
  cases allow s with
  | false => constructor <;> intro bad <;> first | cases bad.1 | cases bad
  | true =>
    cases classify s with
    | none => constructor <;> intro bad <;> first | cases bad.2 | cases bad
    | some pair =>
      obtain ⟨a,b⟩ := pair
      constructor
      · intro eq;cases eq;exact ⟨rfl,rfl⟩
      · rintro ⟨_,hit⟩;cases hit;rfl

def evaluate (allow : Text → Bool) (s : Text) (proto : ObjectId) (h : Heap S) :
    Option (Outcome S Value) :=
  match permission allow s with
  | .rejected .. =>
    let (i,t) := h.allocate (RegExpFault.fault proto)
    some (.throwValue (.object i),t)
  | _ => none

structure Raised (allow : Text → Bool) (s : Text) (proto : ObjectId) (h : Heap S)
    (i : ObjectId) (t : Heap S) : Prop where
  permitted : allow s = true
  reason : ∃ m c, Rejected s m c
  created : h.allocate (RegExpFault.fault proto) = (i,t)
  fresh : h.node i = none
  prototype : t.node i = some (RegExpFault.fault proto)
  frame : ∀ j o, h.node j = some o → t.node j = some o
  state : t.extra = h.extra

theorem evaluate_iff :
    evaluate allow s proto h = some (.throwValue (.object i),t) ↔
      Raised allow s proto h i t := by
  constructor
  · intro ok
    unfold evaluate at ok
    cases hit : permission allow s with
    | denied | unknown => rw [hit] at ok;cases ok
    | rejected m c =>
      rw [hit] at ok
      cases ok
      obtain ⟨policy,bad⟩ := permission_iff.mp hit
      exact ⟨policy,⟨m,c,bad⟩,rfl,h.allocate_fresh (RegExpFault.fault proto),h.node_allocate (RegExpFault.fault proto),
        fun _ _ prior => Heap.allocate_preserves prior (RegExpFault.fault proto),rfl⟩
  · intro ok
    obtain ⟨m,c,bad⟩ := ok.reason
    have phase := permission_iff.mpr ⟨ok.permitted,bad⟩
    rw [evaluate,phase,ok.created]

theorem Raised.skips (proof : Raised allow s proto h i t)
    (later : Value → Heap S → Option (Outcome S Value)) :
    Outcome.after (evaluate allow s proto h) later = some (.throwValue (.object i),t) := by
  rw [evaluate_iff.mpr proof]
  rfl

theorem denied (no : allow s = false) : evaluate allow s proto h = none := by
  rw [evaluate,permission,no]
  rfl

end JsProof.Objects.RegExpLine

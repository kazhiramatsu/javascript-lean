import ObjectRegExpLiteralName

/-! PerformEval rejects the invalid literal while parsing the
generated Script. Host refusal has no interpretation in this branch.
A syntax error is the only allocation caused by this evaluation. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpLiteralName
open Values (Text)
variable {S : Type} {h t : Heap S}

def evaluate (allow : Text → Bool) (s : Text) (proto : ObjectId) (h : Heap S) :
    Option (Outcome S Value) :=
  if allow s && bad s then
    let (i,u) := h.allocate (RegExpFault.fault proto)
    some (.throwValue (.object i),u)
  else none

structure Raised (allow : Text → Bool) (s : Text) (proto : ObjectId) (h : Heap S)
    (i : ObjectId) (t : Heap S) : Prop where
  permitted : allow s = true
  reason : Rejected s
  call : evaluate allow s proto h = some (.throwValue (.object i),t)
  created : h.allocate (RegExpFault.fault proto) = (i,t)
  fresh : h.node i = none
  error : t.node i = some (RegExpFault.fault proto)
  frame : ∀ j o, h.node j = some o → t.node j = some o
  state : t.extra = h.extra

theorem raised (ok : evaluate allow s proto h = some (.throwValue (.object i),t)) :
    Raised allow s proto h i t := by
  have run := ok
  unfold evaluate at ok
  split at ok
  next good =>
    obtain ⟨allow,fail⟩ := Bool.and_eq_true_iff.mp good
    cases ok
    exact ⟨allow,faulty fail,run,rfl,h.allocate_fresh (RegExpFault.fault proto),h.node_allocate _,
      fun _ _ old => Heap.allocate_preserves old _,rfl⟩
  next => cases ok

theorem generated (yes : allow s = true) (hit : bad s = true) (proto : ObjectId) (h : Heap S) :
    Raised allow s proto h (h.allocate (RegExpFault.fault proto)).1
      (h.allocate (RegExpFault.fault proto)).2 := by
  apply raised
  rw [evaluate,yes,hit]
  rfl

theorem Raised.abrupt (ok : Raised allow s proto h i t)
    (later : Value → Heap S → Option (Outcome S Value)) :
    Outcome.after (evaluate allow s proto h) later = some (.throwValue (.object i),t) := by
  rw [ok.call]
  rfl

theorem denied (no : allow s = false) (h : Heap S) :
    evaluate allow s proto h = none := by rw [evaluate,no];rfl

end JsProof.Objects.RegExpLiteralName

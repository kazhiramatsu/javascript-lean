import ObjectRegExpTrailingEscape

/-! Direct eval of a malformed literal under HostEnsureCanCompileStrings.
SyntaxError is allocated before evaluating any Script body or reading
the subsequent source accessor. Unknown syntax and host denial are
outside the accepted execution relation. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpTrailing
open Values (Text)
variable {S : Type} {h t : Heap S}

def evaluate (allow : Text → Bool) (s : Text) (proto : ObjectId) (h : Heap S) :
    Option (Outcome S Value) := do
  if allow s then
    let _ ← diagnose s
    let (j,t) := h.allocate (RegExpFault.fault proto)
    return (.throwValue (.object j),t)
  else none

structure Raised (allow : Text → Bool) (s : Text) (proto : ObjectId) (h : Heap S)
    (j : ObjectId) (t : Heap S) : Prop where
  permitted : allow s = true
  invalid : ∃ e, Bad s e
  allocation : h.allocate (RegExpFault.fault proto) = (j,t)
  novel : h.node j = none
  prototype : t.node j = some (RegExpFault.fault proto)
  preserved : ∀ k o, h.node k = some o → t.node k = some o
  external : t.extra = h.extra

theorem raises (allow : Text → Bool) (permits : allow s = true) (why : Bad s e)
    (proto : ObjectId) (h : Heap S) :
    Raised allow s proto h h.nodes.length (h.allocate (RegExpFault.fault proto)).2 :=
  ⟨permits,⟨e,why⟩,rfl,h.allocate_fresh (RegExpFault.fault proto),
    h.node_allocate (RegExpFault.fault proto),
    fun _ _ old => Heap.allocate_preserves old _,rfl⟩

theorem evaluate_iff :
    evaluate allow s proto h = some (.throwValue (.object i),t) ↔
      Raised allow s proto h i t := by
  constructor
  · intro ok
    unfold evaluate at ok
    split at ok
    next granted =>
      obtain ⟨e,bad,done⟩ := Assign.bind_some_iff.mp ok
      cases done
      exact raises allow granted (diagnosed bad) proto h
    next => cases ok
  · intro ok
    obtain ⟨e,bad⟩ := ok.invalid
    rw [evaluate,ite_eq_left ok.permitted,diagnose_iff.mpr bad,ok.allocation]
    rfl

theorem Raised.skips (ok : Raised allow s proto h i t)
    (readSource : Value → Heap S → Option (Outcome S Value)) :
    Outcome.after (evaluate allow s proto h) readSource =
      some (.throwValue (.object i),t) := by
  rw [evaluate_iff.mpr ok]
  rfl

theorem denied (policy : allow s = false) : evaluate allow s proto (h : Heap S) = none := by
  rw [evaluate,policy]
  rfl

theorem original_error (r : RegExpLine.Raised allow s proto h i t) :
    Raised allow s proto h i t := by
  obtain ⟨m,c,bad⟩ := r.reason
  exact ⟨r.permitted,⟨.line m c,bad⟩,r.created,r.fresh,r.prototype,r.frame,r.state⟩

end JsProof.Objects.RegExpTrailing

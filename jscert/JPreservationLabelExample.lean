import JPreservationLabelCompose
import JPreservationOverride

/-!
The labelled block starts with the expression statement this and breaks
to an outer label. The break carries the earlier value through the
intervening label. The entire trailing list is unreachable.
-/
namespace JsProof.JSCert.Typed.Invariant.Labeled
open Concrete Total Window Control Sequence
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

def readThis := F.stat_expr_1 F.expr_this_0
def stopAt (key : E .t_string) := F.stat_break_1 (F.label_string_1 key)
def series (target : E .t_string) (tail : List Stmt) :=
  [readThis.val,(stopAt target).val] ++ tail.map Subtype.val
def bypass (outer inner : E .t_string) (tail : List Stmt) :=
  wrap outer.val (wrap inner.val (block (series outer tail)))

variable {cfg : Input} {st : St} {cx : Ctx} {key outer inner : E .t_string}

theorem read_this (bridge : Projects (Execution.Derives cfg))
    (state : StateOK st.val) (context : Context st.val cx.val) :
    Effect cfg st.val cx.val readThis.val st.val (result "normal" (cx.val.atN 2)) := by
  have atom := Atom.source (Atom.receiver (c := cx.val))
  have raw : readThis.val = .node "stat_expr" [Concrete.atom "expr_this"] := by
    change op {} "stat_expr" [op {} "expr_this" []] = _
    rw [node_eq (k := "expr_this") (xs := []) r277 rfl]
    exact node_eq r918 (single_ok atom.clean)
  apply segment (s := st) (c := cx) (p := readThis) bridge state context _ _ st.property
  · rw [raw]
    exact .node rfl (.group29 .stat_expr_1) r918 (.args atom .noArgs)
  · rw [raw]
    exact .eval .receiver

theorem stop_at (bridge : Projects (Execution.Derives cfg))
    (state : StateOK st.val) (context : Context st.val cx.val) (name : Name key.val) :
    Effect cfg st.val cx.val (stopAt key).val st.val (result "break" emptyRV (named key.val)) := by
  have raw : (stopAt key).val = .node "stat_break" [named key.val] := by
    change op {} "stat_break" [op {} "label_string" [key.val]] = _
    rw [named_code name]
    exact node_eq r907 (single_ok (named_label name).clean)
  apply segment (s := st) (c := cx) (p := stopAt key) bridge state context _ _ st.property
  · rw [raw]
    exact .node rfl (.group28 .stat_break_1) r907
      (.args (.node rfl (.group13 .label_string_1) r303 (.args (.text name) .noArgs)) .noArgs)
  · rw [raw]
    exact .stopped (named_label name)

theorem carried (bridge : Projects (Execution.Derives cfg))
    (state : StateOK st.val) (context : Context st.val cx.val) (name : Name key.val)
    (tail : List Stmt) (source : ∀ item ∈ tail, Source .t_stat item.val) :
    Block cfg st.val cx.val (series key tail) st.val
      (result "break" (cx.val.atN 2) (named key.val)) := by
  have first := singleton_block (read_this (st := st) (cx := cx) bridge state context)
  have saved : Saved st.val (cx.val.atN 2) := .inr context.receiver
  have step := first.then_do saved (stop_at (st := st) (cx := cx) (key := key) bridge state context name)
  rw [filled saved] at step
  exact step.unreachable (by change "restype_break" ≠ "restype_normal"; decide) tail source

theorem bypass_effect (bridge : Projects (Execution.Derives cfg))
    (state : StateOK st.val) (context : Context st.val cx.val)
    (a : Name outer.val) (b : Name inner.val) (ne : inner.val ≠ outer.val)
    (tail : List Stmt) (source : ∀ item ∈ tail, Source .t_stat item.val) :
    Effect cfg st.val cx.val (bypass outer inner tail) st.val (result "normal" (cx.val.atN 2)) := by
  have body := carried (st := st) (cx := cx) (key := outer) bridge state context a tail source
  have through := label b body.effect
  have different : named inner.val ≠ named outer.val := fun eq => ne (singleton (T.node.inj eq).2)
  rw [missed different] at through
  have found := label a through
  rw [matched] at found
  exact found

end JsProof.JSCert.Typed.Invariant.Labeled

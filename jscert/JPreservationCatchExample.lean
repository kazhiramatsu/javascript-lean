import JPreservationCatchCompose
import JPreservationOverride

/-!
The outer catch raises this. Its finally catches a different value
under the same name. A normal inner handler resumes the outer throw.
An abrupt inner handler replaces it. Both stores must survive either exit.
-/
namespace JsProof.JSCert.Typed.Invariant.Catch
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false


variable {cfg : Input} {s : St} {c : Ctx} {k : E .t_string} {n : Nat}

def raiseThis := F.stat_throw_1 F.expr_this_0
def finish (abrupt : Bool) : Stmt :=
  if abrupt then ReferenceTry.statement false else F.stat_debugger_0
def finishResult (abrupt : Bool) :=
  if abrupt then result "throw" no else result "normal"
def handled (key : E .t_string) (body : Stmt) := F.Some_1 (F.sym42 key body)
def cleanupProgram (key : E .t_string) (abrupt : Bool) :=
  F.stat_try_3 (ReferenceTry.statement false) (handled key (finish abrupt)) F.None_0
def nested (key : E .t_string) (abrupt : Bool) :=
  F.stat_try_3 (ReferenceTry.statement true) (handled key raiseThis)
    (F.Some_1 (cleanupProgram key abrupt))
def twoStores (start : T) (next : Nat) (name : T) :=
  written (written start next name yes) (next+1) name no
def remaining (context : T) (abrupt : Bool) :=
  result "throw" (if abrupt then no else context.atN 2)

theorem flag_canonical (b : Bool) : Canonical (flag b) :=
  canonical (by intro i e; cases e)

theorem this_effect (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK s.val) (hc : Context s.val c.val) :
    Effect cfg s.val c.val raiseThis.val s.val (result "throw" (c.val.atN 2)) := by
  have raw : raiseThis.val = .node "stat_throw" [atom "expr_this"] := by
    change op {} "stat_throw" [op {} "expr_this" []] = _
    rw [node_eq (k := "expr_this") (xs := []) r277 rfl]
    exact node_eq r960 (single_ok (Atom.source (Atom.receiver (c := c.val))).clean)
  apply segment (s := s) (c := c) (p := raiseThis) bridge hs hc _ _ s.property
  · rw [raw]
    exact .node rfl (.group30 .stat_throw_1) r960
      (.args (Atom.source (Atom.receiver (c := c.val))) .noArgs)
  · rw [raw]
    exact .throwExpr .receiver

theorem finish_effect (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK s.val) (hc : Context s.val c.val) (abrupt : Bool) :
    Effect cfg s.val c.val (finish abrupt).val s.val (finishResult abrupt) := by
  cases abrupt with
  | true => exact bool_throw (s := s) (c := c) bridge hs hc false
  | false =>
    have raw : F.stat_debugger_0.val = atom "stat_debugger" :=
      node_eq (k := "stat_debugger") (xs := []) r909 rfl
    apply segment (s := s) (c := c) (p := F.stat_debugger_0) bridge hs hc _ _ s.property
    · rw [raw]
      exact .node rfl (.group28 .stat_debugger_0) r909 .noArgs
    · rw [raw]
      exact .debuggerStmt

theorem cleanup_effect (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK s.val) (hc : Context s.val c.val)
    (alloc : Allocation s.val n) (name : Name k.val) (abrupt : Bool) :
    Effect cfg s.val c.val (cleanupProgram k abrupt).val (written s.val n k.val no)
      (finishResult abrupt) := by
  have h : Ready s.val c.val k.val no n :=
    ⟨hs,hc,alloc,name,.primitive (.boolean false)⟩
  let post : St := ⟨written s.val n k.val no,h.typed s.property c.property⟩
  let cx : Ctx := ⟨caughtCtx c.val n,h.has_context s.property c.property⟩
  have body := bool_throw (s := s) (c := c) bridge hs hc false
  have armEffect := finish_effect (s := post) (c := cx) bridge h.finish h.catch_ctx abrupt
  have found : (cleanupProgram k abrupt).val =
      recover (ReferenceTry.statement false).val k.val (finish abrupt).val absent := by
    change op {} "stat_try" [(ReferenceTry.statement false).val,
      op {} "Some" [op {} "," [k.val,(finish abrupt).val]],(F.None_0 (a := .t_stat)).val] = _
    rw [none_eq]
    exact recover_code body.source name armEffect.source .none
  rw [found]
  exact catch_only bridge body alloc name h.value (flag_canonical false) armEffect

theorem nested_effect (bridge : Projects (Execution.Derives cfg))
    (hs : StateOK s.val) (hc : Context s.val c.val)
    (alloc : Allocation s.val n) (name : Name k.val) (abrupt : Bool) :
    Effect cfg s.val c.val (nested k abrupt).val (twoStores s.val n k.val)
      (remaining c.val abrupt) := by
  have h : Ready s.val c.val k.val yes n :=
    ⟨hs,hc,alloc,name,.primitive (.boolean true)⟩
  let post : St := ⟨written s.val n k.val yes,h.typed s.property c.property⟩
  let cx : Ctx := ⟨caughtCtx c.val n,h.has_context s.property c.property⟩
  have body := bool_throw (s := s) (c := c) bridge hs hc true
  have handler := this_effect (s := post) (c := cx) bridge h.finish h.catch_ctx
  have original : Context post.val c.val := hc.later ((written_frame alloc k.val yes).later hs)
  have next : Allocation post.val (n+1) := alloc.env_step _
  have fin := cleanup_effect (s := post) (c := c) (k := k) bridge h.finish original next name abrupt
  have found : (nested k abrupt).val =
      recover (ReferenceTry.statement true).val k.val raiseThis.val
        (present (cleanupProgram k abrupt).val) := by
    change op {} "stat_try" [(ReferenceTry.statement true).val,
      op {} "Some" [op {} "," [k.val,raiseThis.val]],op {} "Some" [(cleanupProgram k abrupt).val]] = _
    rw [node_eq r70 (single_ok fin.source.clean)]
    exact recover_code body.source name handler.source (.some fin.source)
  have result_eq : carry (result "throw" (cx.val.atN 2)) (finishResult abrupt) =
      remaining c.val abrupt := by
    have eq : cx.val.atN 2 = c.val.atN 2 := scoped_receiver hc n
    rw [eq]
    cases abrupt <;> rfl
  rw [found,← result_eq]
  exact catch_finally bridge body alloc name h.value (flag_canonical true) handler fin

end JsProof.JSCert.Typed.Invariant.Catch

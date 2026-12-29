import Test262DateJSONErrors
import ObjectCreate

/-!
An object with a single throwing getter or throwing method, or an
object made by Object.create(null), is supplied to a borrowed toJSON.
Rows share a growing heap. Every expected exception uses an identity
check against the constructor selected by the source.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateJSONAbrupt
open Objects Objects.Dates DateJSONCall
open GeneratorMeta (V key)

inductive Receiver where
  | bare
  | literal (property : Key) (accessor : Bool) (message : Values.Text)
  deriving Lean.ToExpr

structure Row where
  input : Receiver
  testError : Bool
  deriving Lean.ToExpr

structure Program where
  borrowed : Bool
  rows : List Row
  deriving Lean.ToExpr

def descriptor (get : Bool) (i : ObjectId) : Descriptor :=
  if get then .accessor (some i) none true true else .fresh (.object i)

def literal (k : Key) (get : Bool) (fn : ObjectId) :=
  ({prototype := some 7} : Object).put k (descriptor get fn)

def place (h : H) : Receiver → H
  | .bare => Creation.start h none
  | .literal k access s =>
    let id := h.nodes.length + 1
    let t := (h.allocate (literal k access id)).2
    register (t.allocate DateHintRealm.fn).2 id (.raise s)

inductive Installed (h : H) : Receiver → ObjectId → H → Prop where
  | bare : (∀ hooks, Creation.Creates hooks h none none (.normal (.object i),t)) →
      t.node i = some {} → Installed h .bare i t
  | property : h.node i = none → t.node i = some o → o.own k = some (descriptor b j) →
      o.prototype = some 7 → i ≠ j → t.node j = some DateHintRealm.fn →
      find j t.extra.closures = some (.raise s) →
      Installed h (.literal k b s) i t

theorem installed (h : H) (r : Receiver) : Installed h r h.nodes.length (place h r) := by
  cases r with
  | bare => exact .bare (fun _ => .empty) (h.node_allocate {})
  | literal k b s =>
    let o := literal k b (h.nodes.length+1)
    let t := (h.allocate o).2
    have node := t.node_allocate DateHintRealm.fn
    have id : t.nodes.length = h.nodes.length + 1 := by
      change (h.nodes ++ [o]).length = _
      rw [List.length_append]
      rfl
    change (t.allocate DateHintRealm.fn).2.node t.nodes.length = _ at node
    rw [id] at node
    exact .property (h.allocate_fresh o)
      (Heap.allocate_preserves (h.node_allocate o) DateHintRealm.fn)
      (Object.own_put _ _ _) rfl (Nat.ne_of_lt (Nat.lt_succ_self _)) node (found _ _ _)

def run (h : H) : List Row → Option H
  | [] => some h
  | r::rs => do
    let t := place h r.input
    guard (available t)
    let (c,u) ← ToJSON.run ops t (.object h.nodes.length)
    let next ← observe r.testError c u
    run next rs

inductive Executed : H → List Row → H → Prop where
  | nil : Executed h [] h
  | cons {r : Row} : Installed h r.input i t → DateJSONRealm.Method.json.reads t →
      DateJSONRealm.Invocable t → ToJSON.Steps ops t (.object i) (c,u) →
      Caught r.testError c u next → Executed next rs last → Executed h (r::rs) last

theorem executed {h rows last} (ok : run h rows = some last) : Executed h rows last := by
  induction rows generalizing h with
  | nil => cases ok; exact .nil
  | cons r rs ih =>
    rw [run] at ok
    obtain ⟨good,rest⟩ := DescriptorScripts.guard_then.mp ok
    obtain ⟨⟨_,_⟩,sent,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,checked,after⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨reads,invoke⟩ := ready good
    exact .cons (installed h r.input) reads invoke (ToJSON.run_iff.mp sent)
      (caught checked) (ih after)

def initial := (DateJSONCall.world []).heap

def check (p : Program) := (run initial p.rows).isSome

def Verified (p : Program) :=
  (p.borrowed = true → DateJSONRealm.Method.json.reads initial) ∧
  ∃ t, Executed initial p.rows t

theorem verified {p} (ok : check p = true) : Verified p := by
  refine ⟨fun _ => (DateJSONRealm.ready _ _).reads .json,?_⟩
  unfold check at ok
  cases result : run initial p.rows with
  | none => rw [result] at ok; cases ok
  | some t => exact ⟨_,executed result⟩

end JsProof.Test262.DateJSONAbrupt

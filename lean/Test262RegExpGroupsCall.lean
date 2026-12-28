import Test262RegExpGroupsExec

/-! Assign a new input, invoke the same two functions, then observe
the updated counter and last argument. Expected object references
resolve only after the call. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGroups
open Objects
open Values (Text Datum)
open StringScripts (World proto)
open RegExpClosures (localVar write read_back)
open RegExpCallback (Context invoke Invoked invoked)

inductive Input where
  | datum (d : Datum)
  | object
  deriving Lean.ToExpr

structure Row where
  input : Input
  subject : Text
  count : Datum
  want : Item
  deriving Lean.ToExpr

def assign (n : Names) (h : World) : Input → World
  | .datum d => write h n.group (.primitive d)
  | .object =>
    let (i,t) := h.allocate (proto 0)
    write t n.group (.object i)

inductive Assigned (n : Names) (h : World) : Input → World → Prop where
  | primitive : localVar t n.group = some (.primitive d) →
      t = write h n.group (.primitive d) → Assigned n h (.datum d) t
  | object : h.allocate (proto 0) = (i,t) → h.node i = none →
      localVar u n.group = some (.object i) → u = write t n.group (.object i) →
      Assigned n h .object u

theorem assigned (n : Names) (h : World) (x : Input) : Assigned n h x (assign n h x) := by
  cases x with
  | datum => exact .primitive (read_back ..) rfl
  | object => exact .object rfl (h.allocate_fresh (proto 0)) (read_back ..) rfl

def expected (n : Names) (h : World) : Item → Option Objects.Value
  | .datum d => some (.primitive d)
  | .reference => localVar h n.group

def equal : Option Objects.Value → Option Objects.Value → Bool
  | some (.primitive x),some (.primitive y) => Harness.same x y
  | some (.object i),some (.object j) => decide (i = j)
  | _,_ => false

inductive Same : Option Objects.Value → Option Objects.Value → Prop where
  | primitive : Harness.same x y = true → Same (some (.primitive x)) (some (.primitive y))
  | object : Same (some (.object i)) (some (.object i))

theorem same (ok : equal x y = true) : Same x y := by
  unfold equal at ok
  split at ok
  next => exact .primitive ok
  next => cases of_decide_eq_true ok; exact .object
  next => cases ok

def observe (n : Names) (p : Row) (h : World) :=
  equal (localVar h n.count) (some (.primitive p.count)) &&
  equal (localVar h n.last) (expected n h p.want)

def step (n : Names) (c : Context) (h : World) (p : Row) : Option World := do
  let (.normal _,t) ← invoke c (capture n) (assign n h p.input) p.subject | none
  if observe n p t then return t else none

def Step (n : Names) (c : Context) (h : World) (p : Row) (t : World) :=
  ∃ u v, Assigned n h p.input u ∧ Invoked c (capture n) u p.subject (.normal v,t) ∧
    Same (localVar t n.count) (some (.primitive p.count)) ∧
    Same (localVar t n.last) (expected n t p.want)

theorem stepped (ok : step n c h p = some t) : Step n c h p t := by
  obtain ⟨⟨result,u⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
  cases result with
  | normal v =>
    change (if observe n p u then some u else none) = some t at rest
    split at rest
    next good =>
      cases rest
      obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp good
      exact ⟨_,v,assigned ..,invoked hit,same first,same second⟩
    next => cases rest
  | _ => cases rest

end JsProof.Test262.RegExpGroups

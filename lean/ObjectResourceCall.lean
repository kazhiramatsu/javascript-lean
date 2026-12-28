import ObjectResourceStack

/-!
ECMA-262 draft §7.5. Resource methods use distinct this arguments
and arities. The built-in adoption closure passes exactly one argument.
Only the call boundary can produce effects; a returned error carries
the post-call heap. Missing host semantics remains an outer none.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Resources

structure Invocation where
  fn : ObjectId
  thisArg : Value
  args : List Value
  deriving Repr, DecidableEq, Lean.ToExpr

def Entry.invocation : Entry → Option Invocation
  | .defer f => some ⟨f,.undef,[]⟩
  | .adopt f v => some ⟨f,.undef,[v]⟩
  | .use f i | .wrapped f i => some ⟨f,.object i,[]⟩
  | .awaitOnly => none

def Entry.asyncOnly : Entry → Bool
  | .wrapped .. | .awaitOnly => true
  | _ => false

variable {S : Type}
abbrev Answer (S : Type) := Except Value Value × State S
abbrev Invoke (S : Type) := Invocation → State S → Option (Answer S)

/-- This part of AddDisposableResource starts after method selection.
The caller has established callability. Nullish synchronous values
have no record. A missing async disposer can supply an Await record. -/
def push (k : Kind) (thisArg : Value) (e : Entry) (h : State S) :
    Option (Except Failure Unit × State S) :=
  match thisArg,openStack k thisArg h with
  | .object i,.ok entries =>
    if k = .sync ∧ e.asyncOnly then none else
      some (.ok (),install i k (.pending (e :: entries)) h)
  | _,.error err => some (.error err,h)
  | _,_ => none

theorem pushed {h : State S} {k : Kind} {i : ObjectId} {entries : List Entry}
    (hit : h.extra.stacks i = some (k,.pending entries)) (e : Entry)
    (ok : ¬(k = .sync ∧ e.asyncOnly)) :
    let t := install i k (.pending (e :: entries)) h
    push k (.object i) e h = some (.ok (),t) ∧
    beginDispose k (.object i) t = (.normal (e :: entries),install i k .disposed t) ∧
    t.nodes = h.nodes ∧ t.extra.store = h.extra.store ∧
    (∀ j, j ≠ i → t.extra.stacks j = h.extra.stacks j) := by
  refine ⟨?_,(started (installed ..)).2.1,rfl,rfl,fun _ ne => frame ne ..⟩
  simp only [push,openStack,own hit,ok,ite_false]

theorem closed_push {h : State S} {k : Kind} {i : ObjectId}
    (hit : h.extra.stacks i = some (k,.disposed)) (e : Entry) :
    push k (.object i) e h = some (.error .referenceError,h) := by
  simp only [push,(closed hit).2.1]

theorem no_calls_on_reentry {h : State S} {k : Kind} {i : ObjectId} {entries}
    (hit : h.extra.stacks i = some (k,.pending entries)) :
    let t := (beginDispose k (.object i) h).2
    beginDispose k (.object i) t = (.normal [],t) ∧
    (∀ e, push k (.object i) e t = some (.error .referenceError,t)) := by
  rw [(started hit).2.1]
  exact ⟨(closed (installed ..)).2.2,closed_push (installed ..)⟩

end JsProof.Objects.Resources

import Test262IteratorProxyValueRealm

/-! Retain the trap function, handler, target and receiver as distinct
object identities. A callback, close, or other unmodelled invocation
would taint the trace and could not count as the desired exception. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProxyValue
open Objects Values
open GeneratorMeta (V)
open IteratorTrace (Cell Memory Response stuck)
open IteratorInputs (callback userNext)
open IteratorClosure (userReturn)
open IteratorPlan (staticRead static_get)
open Assignment.Closing (Hooks)

structure Trap where
  done : Bool
  key : Text
  fallback : Datum
  deriving Repr, Lean.ToExpr

def link (l : Layout) (_ : Memory) (i : ObjectId) : Proxies.Link :=
  if decide (i = l.result) then .live l.target l.handler else .ordinary

def lookup (l : Layout) (h : Memory) (i : ObjectId) (m : Proxies.Method) :
    Outcome Cell (Option ObjectId) :=
  if decide (i = l.handler) && decide (m = .read) &&
    decide (staticRead h i getKey = some (.object l.fn)) then
    (.normal (some l.fn),h)
  else (.typeError,h)

theorem lookup_read {l h i m f t} (ok : lookup l h i m = (.normal (some f),t))
    (op : Calls Cell) :
    i = l.handler ∧ m = .read ∧ f = l.fn ∧ t = h ∧
    Get op h i getKey (.object i) h.nodes.length (.normal (.object f),h) := by
  rw [lookup] at ok
  split at ok
  next hit =>
    obtain ⟨a,read⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨index,method⟩ := Bool.and_eq_true_iff.mp a
    cases ok
    exact ⟨of_decide_eq_true index,of_decide_eq_true method,rfl,rfl,static_get (of_decide_eq_true read) _⟩
  · cases ok

def trap (p : Trap) (l : Layout) (h : Memory) (fn handler target : ObjectId)
    (k : Key) (receiver : V) : Response :=
  if decide (fn = l.fn) && decide (handler = l.handler) && decide (target = l.target) &&
      decide (receiver = .object l.result) then
    if k = .string p.key then raise h else (.normal (.primitive p.fallback),h)
  else stuck h

def proxy (p : Trap) (l : Layout) : Proxies.Hooks Cell :=
  {Proxies.inert with link := link l,lookup := lookup l,read := trap p l}

theorem thrown_key {p l h f handler target k self e t}
    (thrown : trap p l h f handler target k self = (.throwValue e,t)) :
    f = l.fn ∧ handler = l.handler ∧ target = l.target ∧ self = .object l.result ∧
    k = .string p.key ∧ raise h = (.throwValue e,t) := by
  rw [trap] at thrown
  split at thrown
  next hit =>
    obtain ⟨a,r⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨d,e'⟩ := Bool.and_eq_true_iff.mp b
    split at thrown
    · exact ⟨of_decide_eq_true d,of_decide_eq_true e',of_decide_eq_true c,of_decide_eq_true r,by assumption,thrown⟩
    · cases thrown
  · cases thrown

def call (i : ObjectId) (p : Trap) : Calls Cell :=
  fun fn self args h =>
    if decide (fn = userNext) && decide (self = .object i) && args.isEmpty then
      let (result,t) := allocate h p.done
      (.normal (.object result),t)
    else stuck h

def ops (i : ObjectId) (p : Trap) : Hooks Cell :=
  ⟨call i p,fun _ id => decide (id = callback) || decide (id = userNext) || decide (id = userReturn)⟩

def context (i : ObjectId) (p : Trap) := {IteratorInputs.context with hooks := ops i p}

theorem advanced {i p fn self args h j t}
    (ok : call i p fn self args h = (.normal (.object j),t)) :
    fn = userNext ∧ self = .object i ∧ args = [] ∧ allocate h p.done = (j,t) := by
  rw [call] at ok
  split at ok
  next hit =>
    obtain ⟨a,s⟩ := Bool.and_eq_true_iff.mp hit
    obtain ⟨method,receiver⟩ := Bool.and_eq_true_iff.mp a
    cases args with
    | cons => cases s
    | nil =>
      cases made : allocate h p.done with
      | mk target h' =>
        rw [made] at ok
        cases ok
        exact ⟨of_decide_eq_true method,of_decide_eq_true receiver,rfl,rfl⟩
  · cases ok

end JsProof.Test262.IteratorProxyValue

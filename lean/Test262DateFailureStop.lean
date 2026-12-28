import Test262DateFailureHarness
import ObjectDateStop

/-!
Resolve valueOf by ordinary object search and call with no arguments.
An arbitrary conversion policy for all other objects cannot affect this
result. Primitive numeric arguments are still converted in source order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateFailure
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open DateTable (Table Ready Invoked)
open DateRealm (Holds)
open DateHook (Hook)
open Conversion (Operations)

variable {h : Harness} {r : Table} {w t : World Nat} {f j i : ObjectId} {e : Epoch}

def ops (h : Harness) (j f : ObjectId) : Operations Nat where
  get a i k := get DateHook.inert a i k (.object i) 2
  callable _ v := decide (v = .object f)
  call a v self vs :=
    if v = .object f ∧ self = .object j ∧ vs = [] then
      some (.throwValue (.object a.nodes.length),(a.allocate (error h)).2)
    else none

def Raises (h : Harness) (w : World Nat) (j f : ObjectId) (t : World Nat) :=
  Conversion.Exotic.run (ops h j f) 0 w.heap (some .number) (.object j) =
    some (.throwValue (exception w),t.heap)

theorem raises (hook : Hook r w j f) (h : Harness) : Raises h w j f (raised h w) := by
  obtain ⟨p,node,missing,parent⟩ := hook.clean
  have no : Get DateHook.inert w.heap j (.symbol 0) (.object j) 2 (.normal .undef,w.heap) :=
    ⟨_,Search.parent hook.node rfl rfl (Search.missing node missing parent),.absent⟩
  have own : Get DateHook.inert w.heap j Conversion.valueOfKey (.object j) 2
      (.normal (.object f),w.heap) :=
    ⟨_,Search.own hook.node (Object.own_put _ _ _),.data⟩
  apply Conversion.Exotic.run_iff.mpr
  refine Conversion.Exotic.FromObject.fallback (method := .undef) (t := w.heap) (get_iff.mp no) rfl ?_
  apply Conversion.Ordinary.thrown
  refine Conversion.Attempts.called (t := w.heap) (v := .object f)
    (out := (.throwValue (exception w),(raised h w).heap)) (get_iff.mp own) ?_ ?_
  · exact decide_eq_true rfl
  · unfold ops
    dsimp only
    rw [ite_eq_left ⟨rfl,rfl,rfl⟩]
    rfl

def coercion (h : Harness) (j : ObjectId) (later : Coerce Nat) : Coerce Nat
  | .object a,w =>
    if a = j then some (.throwValue (exception w),raised h w) else later (.object a) w
  | v,w => numeric v w

theorem numbers (h : Harness) (j : ObjectId) (later : Coerce Nat) (w : World Nat)
    {ns : List Epoch} (safe : ns.all Epoch.safe = true) :
    Converts (coercion h j later) (ns.map Epoch.value) w (.normal ns) w := by
  induction ns with
  | nil => exact .done
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at safe
    have step : coercion h j later x.value w = some (.normal x,w) := by
      have same := numeric_exact safe.1 w
      cases x <;> exact same
    exact .more step (ih safe.2)

structure Stopped (r : Table) (h : Harness) (w : World Nat) (i j f : ObjectId)
    (m : Method) (ns : List Epoch) (ys : List V) (t : World Nat) : Prop where
  path : Invoked r m w i
  call : Raises h w j f t
  caught : Caught h w t (exception w)
  result : ∀ later, Update m (coercion h j later) w i
    (ns.map Epoch.value ++ .object j :: ys) (.throwValue (exception w)) t
  count : t.heap.extra = w.heap.extra

theorem stopped (pre : Ready r w) (live : Available h w)
    (obj : Holds r.realm w i e) (hook : Hook r w j f)
    {m : Method} (allowed : m.listed = true) {ns : List Epoch}
    (position : ns.length < m.arity) (safe : ns.all Epoch.safe = true) (ys : List V) :
    ∃ t, Stopped r h w i j f m ns ys t ∧ Ready r t ∧ Holds r.realm t i e := by
  obtain ⟨caughtErr,ext⟩ := caught live
  obtain ⟨node,slot⟩ := ext.2 _ _ obj.node
  refine ⟨_,⟨DateTable.invoked pre allowed obj.node,raises hook h,caughtErr,?_,ext.1⟩,
    pre.preserved ext,⟨node,slot.trans obj.slot,obj.valid⟩⟩
  intro later
  apply stops_at_throw obj.slot (numbers h j later w safe)
  · rw [coercion,ite_eq_left rfl]
  · rw [List.length_map]; exact position

end JsProof.Test262.DateFailure

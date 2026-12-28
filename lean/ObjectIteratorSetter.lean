import ObjectDefineOwn
import ObjectRules

/-!
ECMA-262 (2025) §7.3.36 SetterThatIgnoresPrototypeProperties on
ordinary receiver objects. The supplied call semantics handles any
user code in the receiver's own slot. Proxies require a separate
implementation of [[GetOwnProperty]] and [[DefineOwnProperty]].
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Setter
open Properties
variable {S : Type}

def fresh (v : Value) : Fields := Fields.full (.fresh v)

def entry (call : Calls S) (h : Heap S) (i : ObjectId) (o : Object)
    (k : Key) (v : Value) : Option (Outcome S Value) :=
  match o.own k with
  | none =>
    match define o k (fresh v) with
    | none => some (.typeError,h)
    | some t => some (.normal .undef,h.setNode i t)
  | some _ => (set call h i k v (.object i) h.nodes.length).map (strictResult .undef)

def invoke (call : Calls S) (h : Heap S) (home : ObjectId) (k : Key)
    (v : Value) : Value → Option (Outcome S Value)
  | .object i => do
    if home = i then return (.typeError,h)
    entry call h i (← h.node i) k v
  | _ => some (.typeError,h)

inductive Assigned (call : Calls S) (h : Heap S) (i : ObjectId)
    (o : Object) (k : Key) (v : Value) : Outcome S Value → Prop where
  | created : o.own k = none → Applied o k (fresh v) t →
      Assigned call h i o k v (.normal .undef,h.setNode i t)
  | rejected : o.own k = none → (¬ ∃ t, Applied o k (fresh v) t) →
      Assigned call h i o k v (.typeError,h)
  | existing : o.own k = some d → Set call h i k v (.object i) h.nodes.length out →
      Assigned call h i o k v (strictResult .undef out)

variable {call : Calls S} {h : Heap S} {home i : ObjectId} {o : Object}
  {k : Key} {v : Value} {out : Outcome S Value}

theorem entry_iff : entry call h i o k v = some out ↔ Assigned call h i o k v out := by
  constructor
  · intro ok
    unfold entry at ok
    cases own : o.own k with
    | none =>
      rw [own] at ok
      cases made : define o k (fresh v) with
      | none =>
        rw [made] at ok
        cases ok
        exact .rejected own (rejected_iff.mp made)
      | some t =>
        rw [made] at ok
        cases ok
        exact .created own (define_iff.mp made)
    | some d =>
      rw [own] at ok
      cases ran : set call h i k v (.object i) h.nodes.length with
      | none => rw [ran] at ok;cases ok
      | some exit =>
        rw [ran] at ok
        cases ok
        exact .existing own (set_iff.mpr ran)
  · intro ok
    cases ok with
    | created own made => rw [entry,own,define_iff.mpr made]
    | rejected own no => rw [entry,own,rejected_iff.mpr no]
    | existing own ran => rw [entry,own,set_iff.mp ran];rfl

theorem cannot_write_home (call : Calls S) (h : Heap S) (home : ObjectId) (k : Key) (v : Value) :
    invoke call h home k v (.object home) = some (.typeError,h) := by
  rw [invoke]
  split
  · rfl
  · contradiction

theorem needs_object (call : Calls S) (h : Heap S) (home : ObjectId) (k : Key) (v self : Value)
    (prim : ∀ i, self ≠ .object i) :
    invoke call h home k v self = some (.typeError,h) := by
  cases self with
  | object i => exact False.elim (prim i rfl)
  | _ => rfl

theorem child_iff (other : home ≠ i) (node : h.node i = some o) :
    invoke call h home k v (.object i) = some out ↔ Assigned call h i o k v out := by
  rw [invoke]
  split
  · contradiction
  rw [node]
  exact entry_iff

theorem fresh_child (other : home ≠ i) (node : h.node i = some o)
    (ext : o.extensible = true) (miss : o.own k = none) (call : Calls S) (v : Value) :
    invoke call h home k v (.object i) =
      some (.normal .undef,h.setNode i (o.put k (.fresh v))) := by
  apply (child_iff other node).mpr
  apply Assigned.created miss
  exact define_iff.mp ((create_iff miss).mpr ⟨rfl,ext,rfl⟩)

theorem closed_child (other : home ≠ i) (node : h.node i = some o)
    (closed : o.extensible = false) (miss : o.own k = none) (call : Calls S) (v : Value) :
    invoke call h home k v (.object i) = some (.typeError,h) := by
  apply (child_iff other node).mpr
  apply Assigned.rejected miss
  rintro ⟨t,made⟩
  have bad := ((create_iff miss).mp (define_iff.mpr made)).2.1
  rw [closed] at bad
  cases bad

theorem strict_failure (other : home ≠ i) (node : h.node i = some o) {d t}
    (own : o.own k = some d)
    (failure : Set call h i k v (.object i) h.nodes.length (.normal false,t)) :
    invoke call h home k v (.object i) = some (.typeError,t) :=
  (child_iff other node).mpr (.existing own failure)

end Setter

end JsProof.Objects.Iteration

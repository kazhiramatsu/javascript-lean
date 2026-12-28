import ObjectIteratorValidation

/-!
The validation failure path closes the underlying object, preserving
the original throw and all state changes during close. A primitive
receiver fails before conversion or any property access. GetIteratorDirect
is entered only after successful validation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace Guard
open Assignment.Closing (Hooks)
open ArraySearch (Offset truncate)
set_option exponentiation.threshold 4096


open Assignment.Closing (close Closed close_iff invoke returnKey)
variable {S : Type}

def after (c : Context S) (i : ObjectId) : Check S → Option (Prepared S)
  | (.normal k,t) => (direct c.hooks t i).map (Outcome.map (fun r => (k,r)))
  | (.typeError,t) => close c.hooks t i .typeError
  | (.throwValue e,t) => close c.hooks t i (.throwValue e)

inductive After (c : Context S) (i : ObjectId) : Check S → Prepared S → Prop where
  | captured (read : Captured c.hooks t i result) :
      After c i (.normal k,t) (result.map (fun r => (k,r)))
  | invalid (closed : Closed c.hooks t i .typeError out) :
      After c i (.typeError,t) out
  | thrown (closed : Closed c.hooks t i (.throwValue e) out) :
      After c i (.throwValue e,t) out

def enter (c : Context S) (ed : Edition) (need : Need) (h : Heap S) (arg : Value) :
    Value → Option (Prepared S)
  | .object i => do
    let checked ← validate c ed h arg need
    after c i checked
  | _ => some (.typeError,h)

inductive Entered (c : Context S) (ed : Edition) (need : Need) (h : Heap S) (arg : Value) :
    Value → Prepared S → Prop where
  | primitive : Entered c ed need h arg (.primitive p) (.typeError,h)
  | symbol : Entered c ed need h arg (.symbol k) (.typeError,h)
  | object (first : Validated c ed h arg need checked) (thenNext : After c i checked out) :
      Entered c ed need h arg (.object i) out

variable {c : Context S} {ed : Edition} {h t : Heap S} {arg self : Value} {need : Need}
  {i : ObjectId} {checked : Check S} {out : Prepared S}

theorem after_iff : after c i checked = some out ↔ After c i checked out := by
  constructor
  · intro ok
    obtain ⟨tag,z⟩ := checked
    cases tag with
    | normal k =>
      obtain ⟨result,got,rfl⟩ := Assign.map_some ok
      exact .captured (direct_iff.mp got)
    | typeError => exact .invalid (close_iff.mp ok)
    | throwValue => exact .thrown (close_iff.mp ok)
  · intro done
    cases done with
    | captured read => rw [after,direct_iff.mpr read]; rfl
    | invalid closed | thrown closed => exact close_iff.mpr closed

theorem enter_iff : enter c ed need h arg self = some out ↔ Entered c ed need h arg self out := by
  constructor
  · intro ok
    cases self with
    | primitive => cases ok; exact .primitive
    | symbol => cases ok; exact .symbol
    | object i =>
      obtain ⟨_,first,last⟩ := Assign.bind_some_iff.mp ok
      exact .object (validate_iff.mp first) (after_iff.mp last)
  · intro done
    cases done with
    | primitive | symbol => rfl
    | object first last =>
      rw [enter,validate_iff.mpr first]
      exact after_iff.mpr last

theorem object_required {v : Value}
    (primitive : ∀ i, v ≠ .object i) : enter c ed need h arg v = some (.typeError,h) := by
  cases v with
  | primitive | symbol => rfl
  | object i => exact False.elim (primitive i rfl)

theorem callback_rejected {got : Outcome S Value}
    (invalid : c.callable h arg = false)
    (read : Get c.hooks.call h i returnKey (.object i) h.nodes.length got) :
    enter c ed .function h arg (.object i) =
      some (.typeError,(invoke c.hooks i got).2) :=
  enter_iff.mpr (.object (.invalid invalid) (.invalid ⟨_,read,rfl⟩))

theorem conversion_failed {err} {got : Outcome S Value}
    (coerce : Strings.Coerced c.numeric h arg .number c.numeric.codec.asNumber (.throwValue err,t))
    (read : Get c.hooks.call t i returnKey (.object i) t.nodes.length got) :
    enter c ed .limit h arg (.object i) =
      some (.throwValue err,(invoke c.hooks i got).2) :=
  enter_iff.mpr (.object (conversion_throw coerce) (.thrown ⟨_,read,rfl⟩))

theorem large_limit_closes {n err u} {got : Outcome S Value}
    (large : tooLarge n = true)
    (coerce : Strings.Coerced c.numeric h arg .number c.numeric.codec.asNumber (.normal n,t))
    (alloc : c.rangeError t = (err,u))
    (read : Get c.hooks.call u i returnKey (.object i) u.nodes.length got) :
    enter c .draft .limit h arg (.object i) =
      some (.throwValue err,(invoke c.hooks i got).2) :=
  enter_iff.mpr (.object (count_rejected coerce (changes large) alloc) (.thrown ⟨_,read,rfl⟩))

theorem captured_only_after_success {k r}
    (ok : Entered c ed need h arg (.object i) (.normal (k,r),t)) :
    ∃ u, Validated c ed h arg need (.normal k,u) ∧
      Captured c.hooks u i (.normal r,t) := by
  generalize eq : (Completion.normal (k,r),t) = out at ok
  cases ok with
  | object valid follow =>
    cases follow with
    | @captured _ result _ cap =>
      obtain ⟨exit,z⟩ := result
      cases exit <;> cases eq
      exact ⟨_,valid,cap⟩
    | invalid closed | thrown closed =>
      obtain ⟨_,_,bad⟩ := closed
      cases bad.trans eq.symm

end Guard

end JsProof.Objects.Iteration

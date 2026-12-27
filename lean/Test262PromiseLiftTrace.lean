import Test262PromiseLiftCheck

/-!
The relation distinguishes receiver errors, constructor access failure and successful selection before the call. A trial can additionally restore a saved descriptor while propagating the same completion and preserving all call effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseLift
open Async (bind_some)

abbrev Action := Val → Heap → Option End

inductive Selected (base : Target) (h : Heap) (k : Action) : End → Prop where
  | error {t : Heap} :
    species h base.location base.value = some (.typeError,t) →
    Selected base h k (.typeError,t)
  | thrown {t : Heap} {e : Val} :
    species h base.location base.value = some (.throwValue e,t) →
    Selected base h k (.throwValue e,t)
  | next {t : Heap} {v : Val} {out : End} :
    species h base.location base.value = some (.normal v,t) →
    k v t = some out → Selected base h k out

theorem selected_iff {base : Target} {h : Heap} {k : Action} {out : End} :
    resume (species h base.location base.value) k = some out ↔ Selected base h k out := by
  constructor
  · intro ok
    unfold resume at ok
    obtain ⟨⟨answer,t⟩,used,last⟩ := bind_some ok
    cases answer with
    | normal => exact .next used last
    | typeError => cases last; exact .error used
    | throwValue => cases last; exact .thrown used
  · intro route
    cases route with
    | error used | thrown used => rw [used]; rfl
    | next used last => rw [used]; exact last

inductive Call (p : Trial) (h : Heap) : End → Prop where
  | recover {out : End} :
    p.method = .recover → invoke h p.base undef (first p.args) = some out → Call p h out
  | primitive : p.method = .cleanup → isObject p.base.value = false → Call p h (.typeError,h)
  | cleanup {out : End} : p.method = .cleanup → isObject p.base.value = true →
    Selected p.base h (closing p.base (first p.args)) out → Call p h out
  | foreignReceiver : p.method = .chain → p.base.branded = false → Call p h (.typeError,h)
  | nativeReceiver {out : End} : p.method = .chain → p.base.branded = true →
    Selected p.base h (create (first p.args) (second p.args)) out → Call p h out
  | absentStatic {out : End} : p.method = .absentStatic → absent h = some out → Call p h out
  | speciesGetter {out : End} :
    p.method = .speciesGetter → callGetter h p.base.value = some out → Call p h out

theorem call_iff {p : Trial} {h : Heap} {out : End} :
    p.raw h = some out ↔ Call p h out := by
  constructor
  · intro ok
    unfold Trial.raw at ok
    cases m : p.method <;> rw [m] at ok
    · exact .recover m ok
    · change cleanup h p.base p.args = _ at ok
      cases b : isObject p.base.value
      · rw [cleanup_primitive _ _ _ b] at ok
        cases ok
        exact .primitive m b
      · rw [cleanup,b] at ok
        exact .cleanup m b (selected_iff.mp ok)
    · change perform p.base (first p.args) (second p.args) h = _ at ok
      cases b : p.base.branded
      · rw [entry_check _ _ _ _ b] at ok
        cases ok
        exact .foreignReceiver m b
      · rw [perform,b] at ok
        exact .nativeReceiver m b (selected_iff.mp ok)
    · exact .absentStatic m ok
    · exact .speciesGetter m ok
  · intro trace
    unfold Trial.raw
    cases trace with
    | recover m ok | absentStatic m ok | speciesGetter m ok => rw [m]; exact ok
    | primitive m b => rw [m]; exact cleanup_primitive _ _ _ b
    | cleanup m b sel =>
      rw [m]
      change cleanup h p.base p.args = _
      rw [cleanup,b]
      exact selected_iff.mpr sel
    | foreignReceiver m b => rw [m]; exact entry_check _ _ _ _ b
    | nativeReceiver m b sel =>
      rw [m]
      change perform p.base (first p.args) (second p.args) h = _
      rw [perform,b]
      exact selected_iff.mpr sel

theorem Call.unique {p : Trial} {h : Heap} {a b : End}
    (x : Call p h a) (y : Call p h b) : a = b :=
  Option.some.inj ((call_iff.mpr x).symm.trans (call_iff.mpr y))

structure Returned (p : Trial) (out : End) : Prop where
  effect : ∃ t, Call p p.initial (out.1,t) ∧ p.finish t = some out.2

theorem returned_iff {p : Trial} {out : End} :
    p.run = some out ↔ Returned p out := by
  constructor
  · intro ok
    unfold Trial.run at ok
    obtain ⟨⟨r,h⟩,before,ok⟩ := bind_some ok
    obtain ⟨after,fixed,last⟩ := bind_some ok
    cases last
    exact ⟨_,call_iff.mp before,fixed⟩
  · rintro ⟨t,call,after⟩
    have raw := call_iff.mpr call
    unfold Trial.run
    rw [raw]
    change (p.finish t >>= fun h => some (out.1,h)) = _
    rw [after]
    rfl

theorem Returned.final_state {p : Trial} {out : End} (trace : Returned p out) :
    ∃ t tail, Call p p.initial (out.1,t) ∧ out.2.extra.ledger = t.extra.ledger ∧
      out.2.extra.captures = t.extra.captures ∧ out.2.extra.trace = t.extra.trace ++ tail := by
  obtain ⟨t,call,finish⟩ := trace.effect
  obtain ⟨ledger,captures,tail,eq⟩ := Trial.preserve finish
  exact ⟨t,tail,call,ledger,captures,eq⟩

end JsProof.Test262.PromiseLift

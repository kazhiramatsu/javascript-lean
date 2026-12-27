import Test262TypedArrayWriteBytes

/-! The typed-array assignment result is true even when a successful
conversion leaves no valid index. Conversion exceptions retain their
post-state. The same internal operation writes a descriptor value after
the separate DefineOwnProperty eligibility checks. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayWrite
open Objects TypedArrays DataViews
open TypedArrayIndex (Valid Snapshot)
open Values (Number Datum)

variable {S : Type}

def put (hook : Primitive S) (c : Layout) (s : State S) (n : Number)
    (v : Objects.Value) : Option (Outcome S Bool) := do
  let (result,t) ← convert hook c s v
  match result with
  | .normal d => return (.normal true,← commit c t n d)
  | .typeError => return (.typeError,t)
  | .throwValue x => return (.throwValue x,t)

inductive ElementWrite (hook : Primitive S) (c : Layout) (s : State S)
    (n : Number) (v : Objects.Value) : Outcome S Bool → Prop where
  | done : Converted hook c s v (.normal d,t) → Mutation c t n d u →
      ElementWrite hook c s n v (.normal true,u)
  | typeError : Converted hook c s v (.typeError,t) → ElementWrite hook c s n v (.typeError,t)
  | thrown : Converted hook c s v (.throwValue x,t) → ElementWrite hook c s n v (.throwValue x,t)

variable {hook : Primitive S} {c : Layout} {s t : State S} {v : Objects.Value}
    {n : Number} {out : Outcome S Bool}

theorem put_iff : put hook c s n v = some out ↔ ElementWrite hook c s n v out := by
  constructor
  · intro ok
    obtain ⟨⟨result,u⟩,cast,rest⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | typeError => cases rest;exact .typeError (convert_iff.mp cast)
    | throwValue => cases rest;exact .thrown (convert_iff.mp cast)
    | normal d =>
      obtain ⟨_,wrote,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact .done (convert_iff.mp cast) (commit_iff.mp wrote)
  · intro step
    cases step with
    | thrown bad | typeError bad => rw [put,convert_iff.mpr bad];rfl
    | done cast write =>
      rw [put,convert_iff.mpr cast]
      change (commit _ _ _ _).bind _ = _
      rw [commit_iff.mpr write];rfl

theorem ElementWrite.unique (first : ElementWrite hook c s n v out)
    (second : ElementWrite hook c s n v other) : out = other :=
  Option.some.inj ((put_iff.mpr first).symm.trans (put_iff.mpr second))

theorem failed (thrown : raw hook s v = some (.throwValue x,t)) (c : Layout) (n : Number) :
    put hook c s n v = some (.throwValue x,t) := put_iff.mpr (.thrown (.thrown thrown))

theorem after_conversion (cast : Converted hook c s v (.normal d,t))
    (invalid : ∀ i, ¬Valid (c.record t) n i) : ElementWrite hook c s n v (.normal true,t) :=
  .done cast (.invalid invalid)

theorem after_detach (cast : Converted hook c s v (.normal d,t))
    (off : t.capacity = .detached) (n : Number) :
    ElementWrite hook c s n v (.normal true,t) := by
  apply after_conversion cast
  intro i valid
  have hit := valid.run
  rw [Layout.record,off,TypedArrayIndex.detached] at hit
  cases hit

theorem successful (ok : ElementWrite hook c s n v (.normal yes,t)) :
    yes = true ∧ ∃ u d, Converted hook c s v (.normal d,u) ∧ Mutation c u n d t := by
  cases ok with
  | done cast updated => exact ⟨rfl,_,_,cast,updated⟩

end JsProof.Test262.TypedArrayWrite

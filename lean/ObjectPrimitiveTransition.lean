import ObjectExoticPrimitive

/-! A relation preserved by each lookup and call is preserved by
the complete primitive conversion. No purity assumption is needed.
The relation can describe a frame, a growing log or both. It applies
equally to normal and abrupt completions. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Conversion

structure Tracks (ops : Operations S) (R : Heap S → Heap S → Prop) : Prop where
  same : ∀ h, R h h
  compose : ∀ {h t u}, R h t → R t u → R h u
  read : ∀ {h i k out}, ops.get h i k = some out → R h out.2
  invoke : ∀ {h f r args out}, ops.call h f r args = some out → R h out.2

variable {S : Type} {ops : Operations S} {R : Heap S → Heap S → Prop}
    {h : Heap S} {i : ObjectId} {k : Key} {hint : Hint} {sym : SymbolId}
    {pref : Option Hint} {out : Outcome S Value} {v : Value}

theorem finish_heap (p : Outcome S (Option Value)) : (finish p).2 = p.2 := by
  rw [finish]
  split <;> rfl

theorem Tracks.attempt (steps : Tracks ops R)
    (tried : Attempts ops h i k result) : R h result.2 := by
  cases tried with
  | typeError read | thrown read | skipped read _ => exact steps.read read
  | called get _ run => exact steps.compose (steps.read get) (steps.invoke run)

theorem Tracks.ordinary (steps : Tracks ops R)
    (proof : Ordinary ops h i hint out) : R h out.2 := by
  cases proof with
  | typeError first | thrown first | immediate first => exact steps.attempt first
  | fallback first second =>
    rw [finish_heap]
    exact steps.compose (steps.attempt first) (steps.attempt second)

theorem Tracks.object (steps : Tracks ops R)
    (proof : Exotic.FromObject ops sym h i pref out) : R h out.2 := by
  cases proof with
  | typeError read | thrown read | invalid read _ _ => have kept := steps.read read;exact kept
  | fallback get _ ordinary => exact steps.compose (steps.read get) (steps.ordinary ordinary)
  | called get _ _ run =>
    rw [Exotic.conclude,finish_heap]
    exact steps.compose (steps.read get) (steps.invoke run)

theorem Tracks.conversion (steps : Tracks ops R)
    (proof : Exotic.Converts ops sym h pref v out) : R h out.2 := by
  cases v with
  | object => exact steps.object proof
  | primitive | symbol => cases proof;exact steps.same _

end JsProof.Objects.Conversion

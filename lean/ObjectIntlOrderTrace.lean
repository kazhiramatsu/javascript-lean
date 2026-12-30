import ObjectIntlOrder

/-!
The observation boundary is the completion of the option reads and
validation. String and numeric hooks may change the heap for the next
property. A throwing getter ends the sequence at that exact property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Order
variable {S : Type}

def run (s : Service) (ops : Hooks S) : List String → Heap S → Option (Outcome S Unit)
  | [],h => some (.normal (),h)
  | k::ks,h => do
    let out ← ops.read h k
    out.bind fun v t => do
      let u ← coerce s ops.ops t k v
      run s ops ks u

inductive Trace (s : Service) (ops : Hooks S) : List String → Heap S → Outcome S Unit → Prop where
  | done : Trace s ops [] h (.normal (),h)
  | failed : ops.read h k = some (.typeError,t) → Trace s ops (k::ks) h (.typeError,t)
  | thrown : ops.read h k = some (.throwValue e,t) → Trace s ops (k::ks) h (.throwValue e,t)
  | more : ops.read h k = some (.normal v,t) → Converted s ops.ops t k v u →
      Trace s ops ks u result → Trace s ops (k::ks) h result

variable {s : Service} {ops : Hooks S} {ks : List String} {h t : Heap S}
  {out : Outcome S Unit} {e : Value}

theorem traced (ok : run s ops ks h = some out) : Trace s ops ks h out := by
  induction ks generalizing h with
  | nil => cases ok; exact .done
  | cons k ks ih =>
    rw [run] at ok
    obtain ⟨⟨a,u⟩,read,res⟩ := Assign.bind_some_iff.mp ok
    cases a with
    | typeError => cases res; exact .failed read
    | throwValue => cases res; exact .thrown read
    | normal v =>
      change (coerce s ops.ops u k v).bind (run s ops ks) = some out at res
      obtain ⟨z,converted,tail⟩ := Assign.bind_some_iff.mp res
      exact .more read (coerced converted) (ih tail)

theorem Trace.aborted (p : Trace s ops ks h (.throwValue e,t)) :
    ∃ before k rest u, ks = before ++ k::rest ∧
      Trace s ops before h (.normal (),u) ∧ ops.read u k = some (.throwValue e,t) := by
  induction ks generalizing h with
  | nil => cases p
  | cons k ks ih =>
    cases p with
    | thrown read => exact ⟨[],k,ks,h,rfl,.done,read⟩
    | more read converted tail =>
      obtain ⟨before,key,rest,u,eq,prior,thrown⟩ := ih tail
      exact ⟨k::before,key,rest,u,congrArg (k :: ·) eq,.more read converted prior,thrown⟩

theorem Trace.covered (p : Trace s ops ks h (.normal (),t)) :
    ∀ k ∈ ks, ∃ u v w z, ops.read u k = some (.normal v,w) ∧ Converted s ops.ops w k v z := by
  induction ks generalizing h with
  | nil => intro k mem; cases mem
  | cons k ks ih =>
    cases p with
    | more read convert tail =>
      intro key mem
      cases mem with
      | head => exact ⟨_,_,_,_,read,convert⟩
      | tail _ rest => exact ih tail key rest

end JsProof.Objects.Intl.Options.Order

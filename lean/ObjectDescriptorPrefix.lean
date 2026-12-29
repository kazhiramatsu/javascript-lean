import ObjectDefineProperties

/-!
A quiescent prefix of ObjectDefineProperties cannot mask a subsequent
invalid attribute value. The failure is independent of every remaining
key and of the destination. No write phase is reached.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Properties.DescriptorPrefix

variable {S : Type}

def Quiet (ops : Hooks S) (fuel : Nat) (h : Heap S) (source : ObjectId) (ks : List Key) : Prop :=
  ∀ k ∈ ks, ∃ d, extract ops fuel h source k = some (.normal d,h)

variable {ops : Hooks S} {fuel source : Nat} {h : Heap S} {ks : List Key} {k : Key}

theorem stopped (quiet : Quiet ops fuel h source ks)
    (bad : extract ops fuel h source k = some (.typeError,h)) (tail : List Key) :
    Collects ops fuel source h (ks ++ (k :: tail)) (.typeError,h) := by
  induction ks with
  | nil => exact .invalid bad
  | cons x xs ih =>
    obtain ⟨d,read⟩ := quiet x (.head _)
    have more := ih (fun a mem => quiet a (.tail _ mem))
    cases d with
    | none => exact .skip read more
    | some fields => exact .take read more

theorem primitive {o : Object} {v : Values.Datum} {w c}
    (node : h.node source = some o)
    (own : o.own k = some (.data (.primitive v) w true c)) :
    extract ops fuel h source k = some (.typeError,h) := by
  simp only [extract,node,own]
  rfl

theorem no_commit {o : Object} {tail : List Key} {v : Values.Datum} {w c}
    (node : h.node source = some o) (order : o.ownKeys = ks ++ (k :: tail))
    (quiet : Quiet ops fuel h source ks)
    (own : o.own k = some (.data (.primitive v) w true c)) (target : ObjectId) :
    DefinesMany ops h fuel target source (.typeError,h) := by
  apply DefinesMany.error node
  rw [order]
  exact stopped quiet (primitive node own) tail

end JsProof.Objects.Properties.DescriptorPrefix

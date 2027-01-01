import FlowLinear

/-! Combinators for non-mutating queries of a given state. The
    intermediate state is unchanged even for nested read programs. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Linear.Query

variable {S A B : Type} {s : S} {x : Code S A} {f : Option A}

def Reads (s : S) (x : Code S A) (f : Option A) := effect x s = f.map fun a => (a,s)

theorem Reads.bind {k : A → Code S B} {g : A → Option B}
    (first : Reads s x f) (next : ∀ a, Reads s (k a) (g a)) :
    Reads s (x.bind k) (f >>= g) := by
  unfold Reads at first ⊢
  rw [sequence,first]
  cases f with
  | none => rfl
  | some a => exact next a

theorem Reads.insist {ok : Bool} (seen : Reads s x f) :
    Reads s (Linear.insist ok x) (do guard ok; f) := by
  cases ok with
  | false => rfl
  | true => exact seen

theorem Reads.fetch {v : Option B} {k : B → Code S A} {g : B → Option A}
    (next : ∀ b, Reads s (k b) (g b)) :
    Reads s (Linear.fetch v k) (v >>= g) := by
  cases v with
  | none => rfl
  | some b => exact next b

theorem Reads.trace {a t} (ok : Reads s x f) :
    VM.Trace expansion (VM.start x s) (VM.start (.done a) t) ↔ f = some a ∧ t = s := by
  unfold Reads at ok
  rw [trace_iff,ok]
  cases f with
  | none => exact ⟨(fun e => nomatch e),fun ⟨e,_⟩ => nomatch e⟩
  | some b =>
    constructor
    · intro eq
      cases eq
      exact ⟨rfl,rfl⟩
    · rintro ⟨eq,rfl⟩
      cases eq
      rfl

end JsProof.Flow.Linear.Query

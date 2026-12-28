import ObjectForInCursor

/-!
A statement-level witness for a loop that always continues normally.
The effect is applied only when a property name is yielded. Each
subsequent internal step consults the most recent heap. The no-repeat
theorem survives arbitrary successful callbacks, although ECMA-262
permits additional implementation choices under certain mutations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.ForIn
open JsProof.Values (Text)
variable {S : Type}

abbrev Body (S : Type) := Text → Heap S → Option (Heap S)

def still : Body S := fun _ h => some h

inductive Walk (body : Body S) : Heap S → Cursor → List Text → Heap S → Prop where
  | done : Step h c .done → Walk body h c [] h
  | skip : Step h c (.skip next) → Walk body h next keys t → Walk body h c keys t
  | emit : Step h c (.emit k next) → body k h = some u → Walk body u next keys t →
      Walk body h c (k::keys) t

abbrev Output (S : Type) := List Text × Heap S

def run (body : Body S) : Nat → Heap S → Cursor → Option (Output S)
  | 0,_,_ => none
  | n+1,h,c => do
    match ← step h c with
    | .done => pure ([],h)
    | .skip next => run body n h next
    | .emit k next =>
      let u ← body k h
      let (ks,t) ← run body n u next
      pure (k::ks,t)

variable {body : Body S} {h t u : Heap S} {c next : Cursor} {k : Text} {ks keys : List Text}

theorem Walk.replay (w : Walk body h c ks t) :
    ∃ cost, ∀ extra, run body (cost + extra) h c = some (ks,t) := by
  induction w with
  | done stop =>
    refine ⟨1,fun extra => ?_⟩
    rw [Nat.add_comm,run,stop.run]
    rfl
  | skip first _ ih =>
    obtain ⟨cost,again⟩ := ih
    refine ⟨cost+1,fun extra => ?_⟩
    rw [Nat.succ_add,run,first.run]
    exact again extra
  | emit first update _ ih =>
    obtain ⟨cost,again⟩ := ih
    refine ⟨cost+1,fun extra => ?_⟩
    rw [Nat.succ_add,run,first.run]
    dsimp only [Bind.bind,Option.bind]
    rw [update]
    dsimp only
    rw [again]
    rfl

theorem unpack {A B : Type} {a : Option A} {f : A → Option B} {b : B}
    (ok : (a >>= f) = some b) : ∃ x, a = some x ∧ f x = some b := by
  cases a with
  | none => cases ok
  | some x => exact ⟨x,rfl,ok⟩

theorem sound {fuel : Nat} (ok : run body fuel h c = some (ks,t)) : Walk body h c ks t := by
  induction fuel generalizing h c ks with
  | zero => cases ok
  | succ n ih =>
    rw [run] at ok
    obtain ⟨progress,stepOk,ok⟩ := unpack ok
    cases progress with
    | done => cases ok; exact .done (step_iff.mp stepOk)
    | skip next => exact .skip (step_iff.mp stepOk) (ih ok)
    | emit k next =>
      dsimp only at ok
      obtain ⟨u,changed,ok⟩ := unpack ok
      obtain ⟨⟨more,last⟩,tail,ok⟩ := unpack ok
      cases ok
      exact .emit (step_iff.mp stepOk) changed (ih tail)

theorem run_iff : (∃ fuel, run body fuel h c = some (ks,t)) ↔ Walk body h c ks t := by
  constructor
  · rintro ⟨_,ok⟩; exact sound ok
  · intro w
    obtain ⟨n,more⟩ := w.replay
    exact ⟨_,more 0⟩

theorem Walk.deterministic (a : Walk body h c ks t) (b : Walk body h c keys u) :
    ks = keys ∧ t = u := by
  obtain ⟨n,first⟩ := a.replay
  obtain ⟨m,second⟩ := b.replay
  have eq := first m
  rw [Nat.add_comm,second] at eq
  exact (Prod.mk.inj (Option.some.inj eq.symm))

theorem Step.skip_monotone (s : Step h c (.skip next)) {q : Text} (seen : q ∈ c.seen) :
    q ∈ next.seen := by
  cases s with
  | parent | visited | removed => exact seen
  | hidden => exact .tail _ seen

theorem Step.fresh (s : Step h c (.emit k next)) :
    k ∉ c.seen ∧ next.seen = k :: c.seen := by
  cases s with
  | visible _ _ _ fresh _ _ => exact ⟨fresh,rfl⟩

theorem Walk.unseen (w : Walk body h c ks t) : ∀ q ∈ ks, q ∉ c.seen := by
  induction w with
  | done => intro q mem; cases mem
  | skip first _ ih => exact fun q mem known => ih q mem (first.skip_monotone known)
  | emit first _ _ ih =>
    intro q mem
    rw [List.mem_cons] at mem
    rcases mem with rfl | tail
    · exact first.fresh.1
    · intro known
      apply ih q tail
      rw [first.fresh.2]
      exact .tail _ known

theorem Walk.once (w : Walk body h c ks t) : ks.Nodup := by
  induction w with
  | done => exact .nil
  | skip _ _ ih => exact ih
  | emit first _ more ih =>
    refine List.nodup_cons.mpr ⟨fun later => more.unseen _ later ?_,ih⟩
    rw [first.fresh.2]
    exact .head _

theorem hidden_shadows {i o d}
    (base : c.base = some i) (node : h.node i = some o) (todo : c.keys o = k::ks)
    (fresh : k ∉ c.seen) (desc : o.own (.string k) = some d) (hidden : d.enumerable = false)
    (more : Walk body h (c.mark k ks) keys t) :
    Walk body h c keys t ∧ k ∉ keys :=
  ⟨.skip (.hidden base node todo fresh desc hidden) more,fun mem => more.unseen k mem (.head _)⟩

theorem Walk.unchanged (w : Walk still h c ks t) : t = h := by
  induction w with
  | done => rfl
  | skip _ _ ih => exact ih
  | emit _ update _ ih => cases update; exact ih

end JsProof.Objects.ForIn

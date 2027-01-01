import FlowInstanceWalk

/-!
Relate OrdinaryHasInstance to the Test262 object relation for the same
receiver and subject. Require agreement only on the branch selected by
the actual heap. A failed or primitive prototype read needs no ancestry
hypothesis. A bound call requires only the delegated instanceof result.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.Instance
open Objects (Outcome)
open Proxy (Agrees lift)
open Objects.HasInstance (Visited ResultOf)

abbrev Result (A : Type) := Option (Outcome Slots A)

def boolean (out : Result Bool) : Result Val := out.map (Outcome.map flag)

structure Operations where
  delegate : Heap → Nat → Val → Result Bool
  prototype : Heap → Nat → Result Val
  walk : Heap → Nat → Nat → Result Bool

def Operations.profile (op : Operations) (m : Module) : Objects.HasInstance.Ops Slots where
  callable := Proxy.enabled m
  target := fun h i => (boundAt h i).map (·.target)
  delegate := op.delegate
  prototype := op.prototype
  walk := op.walk

variable {op : Operations} {m : Module} {s t : World} {i j p : Nat}
  {x y : Val} {h : Heap} {r : Reply} {sys : Machine}

def Aligned (sys : Machine) (m : Module) (op : Operations) (s : World) (x y : Val) : Prop :=
  match Objects.HasInstance.route (op.profile m) s.heap x y with
  | .stop => True
  | .bound target =>
    Agrees sys (.send (.instanceCheck target y)) s (boolean (op.delegate s.heap target y))
  | .inspect i j =>
    Agrees sys (Act.readAt m i (key "prototype")) s (op.prototype s.heap i) ∧
    ∀ p h, op.prototype s.heap i = some (.normal (.object p),h) →
      Agrees sys (search j p) {s with heap := h} (boolean (op.walk h j p))

def continueWith (op : Operations) (j : Nat) : Val → Heap → Result Val
  | .object p, h => boolean (op.walk h j p)
  | _, h => some (.typeError,h)

theorem inspect_match
    (read : Agrees sys (Act.readAt m i (key "prototype")) s (op.prototype s.heap i))
    (steps : ∀ p h, op.prototype s.heap i = some (.normal (.object p),h) →
      Agrees sys (search j p) {s with heap := h} (boolean (op.walk h j p))) :
    Agrees sys (inspect m i j) s
      (boolean ((op.prototype s.heap i).bind (Objects.HasInstance.next (op.profile m) j))) := by
  have eq : boolean ((op.prototype s.heap i).bind (Objects.HasInstance.next (op.profile m) j)) =
      (op.prototype s.heap i).bind (fun a => a.bind (continueWith op j)) := by
    cases op.prototype s.heap i with
    | none => rfl
    | some pair =>
      obtain ⟨value,u⟩ := pair
      cases value with
      | normal v => cases v <;> rfl
      | _ => rfl
  rw [eq,inspect]
  refine read.chain (next := continueWith op j) ?_
  intro v h hit
  cases v with
  | object p => exact steps p h hit
  | _ => exact Runs.done

theorem ordinary_match (valid : Aligned sys m op s x y) :
    Agrees sys (ordinary m x y) s
      (boolean (Objects.HasInstance.run (op.profile m) s.heap x y)) := by
  unfold Aligned Objects.HasInstance.run at *
  unfold ordinary
  apply Agrees.read
  cases x with
  | object i =>
    cases call : Proxy.enabled m s.heap i with
    | false =>
      dsimp only [Objects.HasInstance.route,Operations.profile]
      simp only [call,Bool.false_eq_true,ite_false]
      exact Runs.done
    | true =>
      cases slots : boundAt s.heap i with
      | some b =>
        dsimp only [Objects.HasInstance.route,Operations.profile] at valid ⊢
        simp only [call,slots,ite_true,Option.map_some] at valid ⊢
        exact valid
      | none =>
        dsimp only [Objects.HasInstance.route,Operations.profile] at valid ⊢
        simp only [call,slots,ite_true,Option.map_none] at valid ⊢
        cases y with
        | object j => exact inspect_match valid.1 valid.2
        | _ => exact Runs.done
  | _ => exact Runs.done

theorem ordinary_iff (valid : Aligned sys m op s x y) :
    Runs sys (ordinary m x y) s r t ↔
      ∃ b h, ResultOf (op.profile m) s.heap x y (b,h) ∧
        r = lift (b.map flag) ∧ t = {s with heap := h} := by
  rw [(ordinary_match valid).iff]
  constructor
  · rintro ⟨v,u,found,rfl,rfl⟩
    cases get : Objects.HasInstance.run (op.profile m) s.heap x y with
    | none => rw [get] at found; cases found
    | some out =>
      obtain ⟨b,h⟩ := out
      rw [get] at found
      cases found
      exact ⟨_,_,Objects.HasInstance.run_iff.mp get,rfl,rfl⟩
  · rintro ⟨b,h,result,rfl,rfl⟩
    rw [Objects.HasInstance.run_iff.mpr result]
    exact ⟨_,_,rfl,rfl,rfl⟩

/-- Instantiate the search hypothesis with any executable reader that
covers exactly the finite traversals. The hypothesis includes the
no-result case, so a looping trap cannot certify a negative answer. -/
theorem WalkModel.matches {input : Objects.HasInstance.Read Slots}
    {domain : World → Nat → Prop} {out : Result Bool}
    (model : WalkModel m input p domain) (ok : domain s i)
    (complete : ∀ b h, out = some (b,h) ↔ Visited input p s.heap i (b,h)) :
    Agrees (system m) (search i p) s (boolean out) := by
  cases out with
  | none =>
    intro r t run
    obtain ⟨b,h,seen,_,_⟩ := (model.search_iff ok).mp run
    cases (complete b h).mpr seen
  | some pair =>
    obtain ⟨b,h⟩ := pair
    exact model.forward ((complete b h).mp rfl) rfl ok

theorem WalkModel.computed {input : Objects.HasInstance.Read Slots}
    {domain : World → Nat → Prop} {out : Outcome Slots Bool} {fuel : Nat}
    (model : WalkModel m input p domain) (ok : domain s i)
    (found : Objects.HasInstance.follow input p fuel s.heap i = some out) :
    Agrees (system m) (search i p) s (boolean (some out)) := by
  obtain ⟨b,h⟩ := out
  exact model.forward (Objects.HasInstance.visited found) rfl ok

end JsProof.Flow.Instance

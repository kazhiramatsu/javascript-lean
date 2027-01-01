import FlowDynamicDormantCommand

/-!
Recover every attempted import from a terminating run. With no evaluated
imports, change the host, its state type and initial value arbitrarily.
An actual evaluate instruction in the same position requires an accepted
host call and records its promise identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.DynamicDormantComposition
open DynamicDormant (Env Request Phase Place Closure Command Host initial environment prelude)
open Flow.Linear (effect fetch insist machine expansion)
open Flow (Runs)

def entries : List Command → List Request
  | [] => []
  | .evaluate e :: rest => e :: entries rest
  | _ :: rest => entries rest

variable {σ τ : Type} {host : Host σ} {s t : Env} {x y : σ} {xs : List Command}

theorem Trace.history (run : Trace host xs (s,x) (t,y)) :
    t.entered = s.entered ++ entries xs := by
  rw [trace_iff] at run
  induction xs generalizing s x with
  | nil => cases run; exact (List.append_nil _).symm
  | cons cmd rest ih =>
    rw [DynamicDormant.execute] at run
    obtain ⟨⟨mid,z⟩,one,more⟩ := Objects.Assign.bind_some_iff.mp run
    have tail := ih more
    cases cmd with
    | instantiate place body =>
      cases one
      cases place <;> exact tail
    | repeatedVar key =>
      rw [DynamicDormant.step] at one
      obtain ⟨_,_,same⟩ := Objects.Assign.bind_some_iff.mp one
      cases same
      exact tail
    | evaluate expr =>
      rw [DynamicDormant.step] at one
      obtain ⟨⟨id,next⟩,_,same⟩ := Objects.Assign.bind_some_iff.mp one
      cases same
      exact tail.trans (List.append_assoc _ [expr] _)

theorem Trace.independent (run : Trace host xs (s,x) (t,y)) (noCalls : entries xs = [])
    (other : Host τ) (z : τ) : y = x ∧ Trace other xs (s,z) (t,z) := by
  rw [trace_iff] at run ⊢
  induction xs generalizing s x with
  | nil => cases run; exact ⟨rfl,rfl⟩
  | cons cmd rest ih =>
    rw [DynamicDormant.execute] at run ⊢
    obtain ⟨⟨mid,v⟩,one,more⟩ := Objects.Assign.bind_some_iff.mp run
    cases cmd with
    | evaluate => cases noCalls
    | instantiate place body =>
      cases one
      exact ih more noCalls
    | repeatedVar key =>
      rw [DynamicDormant.step] at one ⊢
      obtain ⟨_,allowed,same⟩ := Objects.Assign.bind_some_iff.mp one
      cases same
      obtain ⟨same,tail⟩ := ih more noCalls
      exact ⟨same,Objects.Assign.bind_some_iff.mpr
        ⟨_,Objects.Assign.bind_some_iff.mpr ⟨_,allowed,rfl⟩,tail⟩⟩

theorem declaration_only (strict : Bool) (p : DynamicDormant.Program) :
    entries (p.code strict) = [] := by
  rw [DynamicDormant.Program.code,prelude]
  cases p.duplicate <;> rfl

theorem direct (strict duplicate : Bool) (expr : Request) :
    Trace host (prelude strict duplicate ++ [.evaluate expr]) (initial strict,x) (t,y) ↔
      ∃ id, host expr x = some (id,y) ∧
        t = {environment strict duplicate with completion := some (.promise id),entered := [expr]} := by
  rw [trace_iff,DynamicDormant.direct]
  dsimp only
  constructor
  · intro done
    rcases hit : host expr x with _|⟨id,u⟩ <;> rw [hit] at done
    · contradiction
    · cases done; exact ⟨id,rfl,rfl⟩
  · rintro ⟨id,hit,rfl⟩
    rw [hit]
    rfl

end JsProof.Test262.DynamicDormantComposition

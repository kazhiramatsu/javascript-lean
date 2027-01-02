import FlowPartialSequence

/-!
A machine characterization of prefix safety. Each reachable instruction
must be supported, and each reached request authorized in its actual
world. A final answer must establish the postcondition. A safe computation
with no answer must keep stepping, even for non-periodic recursion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow

open Conditions VM
variable {W Q R A B : Type} {e : Expansion W Q R} {m : System W Q R}
  {p : Plan W Q R A} {post : Post W A} {s t : W} {q : Q}
  {c d : Config W Q R A}

theorem Visits.locate (site : Visits e p s q t) (stack : Stack W Q R B A) :
    ∃ (C : Type) (f : R → Plan W Q R C) (k : Stack W Q R B C),
      Trace e (.active p s stack) (.active (.request q f) t k) := by
  induction site with
  | here => exact ⟨_,_,stack,.refl⟩
  | read _ ih | write _ ih =>
    obtain ⟨_,_,_,path⟩ := ih stack
    exact ⟨_,_,_,.next rfl path⟩
  | @inside _ _ _ _ _ f _ ih =>
    obtain ⟨_,_,_,path⟩ := ih (.push f stack)
    exact ⟨_,_,_,.next rfl path⟩
  | after ran _ ih =>
    obtain ⟨_,_,_,path⟩ := ih stack
    exact ⟨_,_,_,.next rfl ((forward ran (.push _ stack)).trans (.next rfl path))⟩

namespace Partial

def Allowed (m : System W Q R) (post : Post W A) : Config W Q R A → Prop
  | .active (.blocked _) _ _ => False
  | .active (.request q _) s _ => m.permit q s
  | .active (.done a) t .empty => post a t
  | _ => True

def SafePath (m : System W Q R) (post : Post W A) (c : Config W Q R A) :=
  ∀ d, Trace m.expand c d → Allowed m post d

/-- The obligations still pending at a return. -/
def resume (m : System W Q R) (post : Post W A) :
    {B : Type} → Stack W Q R A B → Post W B
  | _, .empty => post
  | _, .push k rest => fun r t => Valid m (k r) (resume m post rest) t

def Pending (m : System W Q R) (post : Post W A) : Config W Q R A → Prop
  | .active p s k => Valid m p (resume m post k) s

theorem Pending.allowed (ok : Pending m post c) : Allowed m post c := by
  cases c with
  | active x s k =>
    cases x with
    | blocked => exact ok.supported _ .unsupported
    | request => exact ok.policy _ _ .here
    | read | write => trivial
    | done =>
      cases k with
      | empty => exact ok.result _ _ .done
      | push => trivial

theorem Pending.advance (ok : Pending m post c) (edge : step m.expand c = .more d) :
    Pending m post d := by
  cases c with
  | active x s k =>
    cases x with
    | blocked => cases edge
    | done =>
      cases k with
      | empty => cases edge
      | push => cases edge; exact ok.result _ _ .done
    | read =>
      cases edge
      exact ⟨fun _ _ hit => ok.policy _ _ (.read hit),fun _ bad => ok.supported _ (.read bad),
        fun _ _ ran => ok.result _ _ (.read ran)⟩
    | write =>
      cases edge
      exact ⟨fun _ _ hit => ok.policy _ _ (.write hit),fun _ bad => ok.supported _ (.write bad),
        fun _ _ ran => ok.result _ _ (.write ran)⟩
    | request =>
      cases edge
      refine ⟨fun _ _ hit => ok.policy _ _ (.inside hit),
        fun _ bad => ok.supported _ (.inside trivial bad),?_⟩
      intro r t ran
      exact ⟨fun _ _ hit => ok.policy _ _ (.after ran hit),
        fun _ bad => ok.supported _ (.after trivial ran bad),
        fun _ _ rest => ok.result _ _ (.request trivial ran rest)⟩

theorem Pending.safe (ok : Pending m post c) : SafePath m post c := by
  intro d trace
  induction trace with
  | refl => exact ok.allowed
  | next edge _ ih => exact ih (ok.advance edge)

theorem safePath_iff : SafePath m post (VM.start p s) ↔ Valid m p post s := by
  refine ⟨fun safe => ⟨?_,?_,?_⟩,fun ok => Pending.safe ok⟩
  · intro q t hit
    obtain ⟨_,_,_,path⟩ := hit.locate .empty
    exact safe _ path
  · intro f bad
    cases f with
    | denied => exact bad.reached.2 trivial
    | unsupported =>
      obtain ⟨_,_,path⟩ := bad.locate .empty
      exact safe _ path
  · intro a t ran
    exact safe _ (VM.execution_iff.mpr ran)

theorem Valid.spins_iff (ok : Valid m p post s) :
    Spins m.expand (VM.start p s) ↔ ¬ wp m p post s := by
  refine ⟨Conditions.diverges,?_⟩
  intro no
  refine ⟨Trace m.expand (VM.start p s),.refl,?_⟩
  intro d path
  cases d with
  | active x t k =>
    cases x with
    | blocked => exact False.elim (safePath_iff.mpr ok _ path)
    | done a =>
      cases k with
      | empty =>
        exact False.elim (no (total_iff.mpr ⟨ok,a,t,VM.execution_iff.mp path⟩))
      | push => exact ⟨_,rfl,path.trans (.next rfl .refl)⟩
    | read | write | request => exact ⟨_,rfl,path.trans (.next rfl .refl)⟩

end Partial
end JsProof.Flow

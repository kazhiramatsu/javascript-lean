import FlowProxyHandler
/-!
Relate a single revocation slot to ObjectProxyRevocation while the
surrounding heap may contain other live or revoked proxies. The embedded
revoker keeps an index into the shared slot. A cleared slot retains no
target or handler and reads as an empty revoker on every subsequent call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Proxy
open Objects.Proxies.Forward (Endpoint)
namespace Revoke
open Objects.Proxies.Forward.Revocation (State Store created)

variable {sys : Machine} {h : Heap} {s : World} {i j : Nat} {pair : Pair}

theorem allocated (h : Heap) (p : Pair) :
    link (reserve h p) h.nodes.length = .live p := by
  rw [link,reserve,lookup,ite_eq_left rfl]

theorem cleared_slot (slots : List (Nat × Option Pair))
    (live : lookup i slots = .live pair) :
    lookup i (release i slots) = .revoked := by
  induction slots with
  | nil => cases live
  | cons entry rest ih =>
    obtain ⟨k,v⟩ := entry
    by_cases eq : i = k
    · rw [release,ite_eq_left eq,lookup,ite_eq_left eq]
    · cases v <;> rw [lookup,ite_eq_right eq] at live <;>
        rw [release,ite_eq_right eq,lookup,ite_eq_right eq] <;> exact ih live

theorem untouched_slot (slots : List (Nat × Option Pair)) (ne : j ≠ i) :
    lookup j (release i slots) = lookup j slots := by
  induction slots with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨k,v⟩ := entry
    by_cases eq : i = k
    · cases eq
      cases v <;> simp only [release,lookup,ne,↓reduceIte]
    · cases v <;> rw [release,ite_eq_right eq,lookup,lookup,ih]

theorem cleared (live : link h i = .live pair) :
    link (clear h i) i = .revoked ∧
      (∀ j, j ≠ i → link (clear h i) j = link h j) ∧
      (clear h i).nodes = h.nodes ∧ (clear h i).extra.privateSlots = h.extra.privateSlots :=
  ⟨cleared_slot _ live,fun _ ne => untouched_slot _ ne,rfl,rfl⟩

theorem first (live : link s.heap i = .live pair) :
    Runs sys (revoke i) s (.ok .undef) {s with heap := clear s.heap i} := by
  rw [revoke,Runs.read_iff,live]
  exact .write .done

theorem again (off : link s.heap i = .revoked) :
    Runs sys (revoke i) s (.ok .undef) s := by
  rw [revoke,Runs.read_iff,off]
  exact .done

def project (i : Nat) (h : Heap) : Store :=
  ⟨h.nodes,match link h i with
   | .ordinary => ⟨none,.ordinary⟩
   | .revoked => ⟨none,.revoked⟩
   | .live p => created i p.target p.handler⟩

theorem projection (live : link h i = .live pair) :
    Objects.Proxies.Forward.Revocation.revoke (project i h) =
      (.normal .undef,project i (clear h i)) := by
  unfold project
  rw [live,(cleared live).1]
  rfl

theorem twice (live : link s.heap i = .live pair) :
    let after := {s with heap := clear s.heap i}
    Runs sys (Act.bind (revoke i) (fun _ => revoke i)) s (.ok .undef) after ∧
      Objects.Proxies.Forward.Revocation.revoke (project i after.heap) =
        (.normal .undef,project i after.heap) := by
  constructor
  · exact (first live).thenDo (again (cleared live).1)
  · dsimp only
    unfold project
    rw [(cleared live).1]
    rfl

theorem disabled (off : link s.heap i = .revoked) (m : Module) (name : Key) (n : Nat) :
    Runs sys (route m name (n+1) i) s (.error .typeError) s := by
  rw [route,Runs.read_iff,links,off]
  exact .done

theorem after_revoke {A : Type} (live : link s.heap i = .live pair)
    (m : Module) (name : Key) (direct : Nat → Action A)
    (trapped : Nat → Nat → Nat → Action A) :
    Runs sys (Act.bind (revoke i) (fun _ => through m i name direct trapped))
      s (.error .typeError) {s with heap := clear s.heap i} := by
  apply (first live).thenDo
  exact (disabled (cleared live).1 m name i).aborted

end Revoke
end JsProof.Flow.Proxy

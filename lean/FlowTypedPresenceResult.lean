import FlowProxyTarget
import FlowTypedPresenceRun

/-! Compare the single-proxy Test262 semantics with the language
machine. A projected final heap replaces just the heap in the world.
The conversion to a Boolean value is applied only on normal return. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PresenceBridge
open Objects (Outcome Object)
open Objects.Proxies.Presence (Hooks keyValue)
open Proxy (Agrees Target links lift)
variable {s t : World} {m : Module} {sys : Machine} {k : Key}
  {i handler target fn : Nat} {hooks : Hooks Slots} {v : Val}

def rendered (out : Option (Outcome Slots Bool)) : Option (Outcome Slots Val) :=
  out.map (Outcome.map flag)

theorem chained {A : Type} {p : Action A} {q : Option (Outcome Slots A)}
    {rest : A → Action Val} {resume : A → Heap → Option (Outcome Slots Bool)}
    (first : Agrees sys p s q)
    (later : ∀ a h, q = some (.normal a,h) →
      Agrees sys (rest a) {s with heap:=h} (rendered (resume a h))) :
    Agrees sys (Act.bind p rest) s (rendered (Outcome.after q resume)) := by
  have swap : rendered (Outcome.after q resume) =
      q.bind (fun o => o.bind (fun a h => rendered (resume a h))) := by
    cases q with
    | none => rfl
    | some pair => obtain ⟨c,h⟩ := pair; cases c <;> rfl
  rw [swap]
  exact Agrees.chain first later

theorem through_result {A B : Type} {p : Action A} {q : Action B}
    {rest : A → Action B} {a : A} {output : Option (Outcome Slots B)}
    {post : Heap} (prefixRun : Runs sys p s (.ok a) {s with heap:=post}) (eq : rest a = q)
    (ok : Agrees sys q {s with heap:=post} output) :
    Agrees sys (Act.bind p rest) s output := by
  cases output with
  | none => exact fun _ _ run => ok _ _ (eq ▸ (Proxy.after_ok prefixRun).mp run)
  | some pair =>
    obtain ⟨c,h⟩ := pair
    exact prefixRun.thenDo (eq.symm ▸ ok)

theorem truth_eq (v : Val) : truth v = Objects.Properties.truthy v := by
  cases v <;> rfl

theorem key_eq (k : Key) : Flow.keyValue k = keyValue k := by
  cases k <;> rfl

end JsProof.Flow.PresenceBridge

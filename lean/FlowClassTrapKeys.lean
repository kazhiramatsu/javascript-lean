import FlowClassTrapCall

/-! Convert the trap list before enforcing the ownKeys invariant.
    A non-key is an observable TypeError, not an unsupported program.
    Filter by enumerability only after checking the complete key list. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ProxyEffects.EffectsFlow
open Objects
open GeneratorMeta (V key str num flag)
open Values (Text)
open Flow.Linear (effect machine sequence fetch insist isolate)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)

def collect : List V → Code (Option (List Key))
  | [] => .done (some [])
  | .primitive (.text s)::vs =>
    (collect vs).bind fun ks => .done (ks.map (List.cons (.string s)))
  | .symbol i::vs =>
    (collect vs).bind fun ks => .done (ks.map (List.cons (.symbol i)))
  | _ => .done none

theorem collected (vs h) : effect (collect vs) h = some (keys vs,h) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases v with
    | object => rfl
    | symbol i =>
      rw [collect,sequence,ih,keys]
      cases keys vs <;> rfl
    | primitive d =>
      cases d with
      | text s =>
        rw [collect,sequence,ih,keys]
        cases keys vs <;> rfl
      | _ => rfl

def enumerate (onlyEnum : Bool) : List Key → Code (List Text)
  | [] => .done []
  | .symbol _::ks => .read fun _ => enumerate onlyEnum ks
  | .string t::ks =>
    .read fun h =>
    let keep := !onlyEnum || (h.target.own (.string t)).any Descriptor.enumerable
    (enumerate onlyEnum ks).bind fun tail => .done (if keep then t::tail else tail)

theorem enumerated (onlyEnum ks h) :
    effect (enumerate onlyEnum ks) h = some (names h.target onlyEnum ks,h) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    cases k with
    | symbol => exact ih
    | string t => rw [enumerate,effect,sequence,ih]; rfl

def own (onlyEnum : Bool) (vs : List V) : Code ResultValue :=
  (collect vs).bind fun
    | none => .done .typeError
    | some ks => .read fun h =>
      if Proxies.honorsKeys h.target ks then
        (enumerate onlyEnum ks).bind fun xs => .done (.normal (.names xs))
      else .done .typeError

theorem own_effect (onlyEnum vs h) :
    effect (own onlyEnum vs) h = some (ownKeys h.target onlyEnum vs,h) := by
  rw [own,sequence,collected,ownKeys]
  cases keys vs with
  | none => rfl
  | some ks =>
    dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
    cases Proxies.honorsKeys h.target ks with
    | false => rfl
    | true => rw [ite_eq_left rfl,sequence,enumerated]; rfl

theorem complete_keys {onlyEnum vs h xs t}
    (observed : Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (own onlyEnum vs) h)
      (Flow.VM.start (.done (.normal (.names xs))) t))
    (closed : h.target.extensible = false) :
    t = h ∧ ∃ ks, keys vs = some ks ∧ ks.Nodup ∧
      (∀ k, k ∈ ks ↔ k ∈ h.target.ownKeys) ∧ xs = names h.target onlyEnum ks := by
  rw [Flow.Linear.trace_iff,own_effect,ownKeys] at observed
  cases hs : keys vs with
  | none => rw [hs] at observed; cases observed
  | some ks =>
    rw [hs] at observed
    dsimp only at observed
    cases ok : Proxies.honorsKeys h.target ks with
    | false => rw [ok] at observed; cases observed
    | true =>
      rw [ok,ite_eq_left rfl] at observed
      cases observed
      obtain ⟨a,b⟩ := (Proxies.closed_keys closed).mp ok
      exact ⟨rfl,ks,rfl,a,b,rfl⟩

end JsProof.Test262.ProxyEffects.EffectsFlow

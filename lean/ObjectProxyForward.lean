import ObjectProxyDispatch

/-!
ECMA-262 2025 §10.5. Every absent trap re-enters the same method
on the current target with the heap returned by GetMethod. A selected
trap retains the target and handler captured BEFORE GetMethod, even if
the handler getter revoked that proxy during the lookup. An exhausted
depth budget is unsupported, never an ECMAScript completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Proxies.Forward
open Values

variable {S : Type}

abbrev Links (S : Type) := Heap S → ObjectId → Link
abbrev Lookup (S : Type) := Heap S → ObjectId → Option (Outcome S (Option ObjectId))
abbrev Enabled (S : Type) := Heap S → ObjectId → Bool

def methodValue (eligible : Enabled S) (h : Heap S) : Value → Outcome S (Option ObjectId)
  | .primitive .undef | .primitive .null => (.normal none,h)
  | .object f => if eligible h f then (.normal (some f),h) else (.typeError,h)
  | _ => (.typeError,h)

def ordinaryLookup (call : Calls S) (eligible : Enabled S) (k : Key) : Lookup S :=
  fun h owner => do
    let result ← Objects.get call h owner k (.object owner) h.nodes.length
    result.bind fun v t => some (methodValue eligible t v)

inductive Endpoint where
  | ordinary (base : ObjectId)
  | trap (fn handler target : ObjectId)
  deriving DecidableEq, Repr

def route (links : Links S) (lookup : Lookup S) : Nat → Direct S Endpoint
  | 0,_,_ => none
  | fuel+1,h,i =>
    match links h i with
    | .ordinary => some (.normal (.ordinary i),h)
    | .revoked => some (.typeError,h)
    | .live target handler => do
      let found ← lookup h handler
      found.bind fun chosen t =>
        match chosen with
        | none => route links lookup fuel t target
        | some f => some (.normal (.trap f handler target),t)

inductive Reaches (links : Links S) (lookup : Lookup S) :
    Heap S → ObjectId → Nat → Outcome S Endpoint → Prop where
  | ordinary : links h i = .ordinary →
      Reaches links lookup h i 1 (.normal (.ordinary i),h)
  | revoked : links h i = .revoked → Reaches links lookup h i 1 (.typeError,h)
  | chosen : links h i = .live target handler →
      lookup h handler = some (.normal (some f),t) →
      Reaches links lookup h i 1 (.normal (.trap f handler target),t)
  | illTyped : links h i = .live target handler →
      lookup h handler = some (.typeError,t) →
      Reaches links lookup h i 1 (.typeError,t)
  | thrown : links h i = .live target handler →
      lookup h handler = some (.throwValue e,t) →
      Reaches links lookup h i 1 (.throwValue e,t)
  | forward : links h i = .live target handler →
      lookup h handler = some (.normal none,t) →
      Reaches links lookup t target n answer → Reaches links lookup h i (n+1) answer

variable {links : Links S} {lookup : Lookup S} {n fuel : Nat}
  {h t : Heap S} {i target handler f : ObjectId} {answer : Outcome S Endpoint}

theorem absent (live : links h i = .live target handler)
    (skip : lookup h handler = some (.normal none,t)) :
    route links lookup (fuel+1) h i = route links lookup fuel t target := by
  rw [route,live]; dsimp only; rw [skip];rfl

theorem selected (live : links h i = .live target handler)
    (pick : lookup h handler = some (.normal (some f),t)) :
    route links lookup (fuel+1) h i = some (.normal (.trap f handler target),t) := by
  rw [route,live]; dsimp only; rw [pick];rfl

theorem Reaches.run (proof : Reaches links lookup h i n answer) (enough : n ≤ fuel) :
    route links lookup fuel h i = some answer := by
  induction proof generalizing fuel with
  | ordinary live => cases fuel with
    | zero => cases enough
    | succ => rw [route,live]
  | revoked dead => cases fuel with
    | zero => cases enough
    | succ => rw [route,dead]
  | chosen live picked => cases fuel with
    | zero => cases enough
    | succ => exact selected live picked
  | illTyped live bad => cases fuel with
    | zero => cases enough
    | succ => rw [route,live]; dsimp only; rw [bad];rfl
  | thrown live bad => cases fuel with
    | zero => cases enough
    | succ => rw [route,live]; dsimp only; rw [bad];rfl
  | forward live skip _ ih => cases fuel with
    | zero => cases enough
    | succ => rw [absent live skip]; exact ih (Nat.le_of_succ_le_succ enough)

theorem route_iff :
    route links lookup fuel h i = some answer ↔ ∃ cost, cost ≤ fuel ∧ Reaches links lookup h i cost answer := by
  refine ⟨?_,fun ⟨_,enough,proved⟩ => proved.run enough⟩
  induction fuel generalizing h i with
  | zero => intro eq; cases eq
  | succ n ih =>
    intro eq
    have one : 1 ≤ n+1 := Nat.succ_le_succ (Nat.zero_le _)
    rw [route] at eq
    cases live : links h i with
    | ordinary => rw [live] at eq; cases eq; exact ⟨_,one,.ordinary live⟩
    | revoked => rw [live] at eq; cases eq; exact ⟨_,one,.revoked live⟩
    | live target owner =>
      rw [live] at eq
      dsimp only at eq
      cases found : lookup h owner with
      | none => rw [found] at eq; cases eq
      | some v =>
        rw [found] at eq
        obtain ⟨answer,t⟩ := v
        cases answer with
        | normal selected =>
          cases selected with
          | none =>
            obtain ⟨k,le,proved⟩ := ih (h := t) (i := target) eq
            exact ⟨_,Nat.succ_le_succ le,.forward live found proved⟩
          | some => cases eq; exact ⟨_,one,.chosen live found⟩
        | typeError => cases eq; exact ⟨_,one,.illTyped live found⟩
        | throwValue => cases eq; exact ⟨_,one,.thrown live found⟩

theorem Reaches.unique {k out} (proof : Reaches links lookup h i n answer)
    (other : Reaches links lookup h i k out) : answer = out :=
  Option.some.inj ((proof.run (Nat.le_max_left n k)).symm.trans
    (other.run (Nat.le_max_right n k)))

end JsProof.Objects.Proxies.Forward

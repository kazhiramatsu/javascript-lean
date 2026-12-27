import ObjectTag
import ObjectRules

/-!
Forward a read across any number of transparent outer proxies, preserving
the actual receiver. The last proxy over an ordinary target uses the shared
Get implementation with post-trap target descriptor validation. The
ordinary target and its prototype path are ordinary throughout the read.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Tagging
open Values

variable {S : Type}

def read (hooks : Proxies.Hooks S) (call : Calls S) (k : Key) (receiver : Value)
    (h : Heap S) (i : ObjectId) : Nat → Option (Outcome S Value)
  | 0 => none
  | fuel+1 =>
    match hooks.link h i with
    | .ordinary => Objects.get call h i k receiver h.nodes.length
    | .revoked => some (.typeError,h)
    | .live target handler =>
      if hooks.link h target = .ordinary then Proxies.get hooks call h i k receiver
      else
        (hooks.lookup h handler .read).bind fun trap t =>
          match trap with
          | none => read hooks call k receiver t target fuel
          | some _ => none

inductive Reads (hooks : Proxies.Hooks S) (call : Calls S) (k : Key) (receiver : Value) :
    Heap S → ObjectId → Nat → Outcome S Value → Prop where
  | ordinary : hooks.link h i = .ordinary → Get call h i k receiver h.nodes.length out →
      Reads hooks call k receiver h i (n+1) out
  | revoked : hooks.link h i = .revoked → Reads hooks call k receiver h i (n+1) (.typeError,h)
  | single : hooks.link h i = .live target handler → hooks.link h target = .ordinary →
      Proxies.get hooks call h i k receiver = some out → Reads hooks call k receiver h i (n+1) out
  | forward : hooks.link h i = .live target handler → hooks.link h target ≠ .ordinary →
      hooks.lookup h handler .read = (.normal none,t) → Reads hooks call k receiver t target n out →
      Reads hooks call k receiver h i (n+1) out
  | lookupError : hooks.link h i = .live target handler → hooks.link h target ≠ .ordinary →
      hooks.lookup h handler .read = (.typeError,t) →
      Reads hooks call k receiver h i (n+1) (.typeError,t)
  | lookupThrow : hooks.link h i = .live target handler → hooks.link h target ≠ .ordinary →
      hooks.lookup h handler .read = (.throwValue e,t) →
      Reads hooks call k receiver h i (n+1) (.throwValue e,t)

variable {hooks : Proxies.Hooks S} {call : Calls S} {k : Key} {receiver : Value}
  {h t u : Heap S} {i n goal owner fn : Nat} {out : Outcome S Value}

theorem read_iff :
    read hooks call k receiver h i n = some out ↔ Reads hooks call k receiver h i n out := by
  constructor
  · induction n generalizing i h with
    | zero => intro eq; cases eq
    | succ n ih =>
      rw [read]
      cases link : hooks.link h i with
      | ordinary =>
        intro eq
        exact .ordinary link (get_iff.mpr eq)
      | revoked => intro eq; cases eq; exact .revoked link
      | live target handler =>
        dsimp only
        by_cases base : hooks.link h target = .ordinary
        · rw [ite_eq_left base]
          exact Reads.single link base
        rw [ite_eq_right base]
        cases trap : hooks.lookup h handler .read with
        | mk r next =>
          cases r with
          | normal chosen =>
            cases chosen with
            | none => intro eq; exact .forward link base trap (ih eq)
            | some => intro eq; cases eq
          | typeError => intro eq; cases eq; exact .lookupError link base trap
          | throwValue => intro eq; cases eq; exact .lookupThrow link base trap
  · intro step
    induction step with
    | ordinary plain observed => rw [read,plain]; exact get_iff.mp observed
    | revoked dead => rw [read,dead]
    | single live plain ran =>
      rw [read,live]
      dsimp only
      rw [ite_eq_left plain,ran]
    | forward live nested missing _ later =>
      rw [read,live]
      dsimp only
      rw [ite_eq_right nested,missing]
      exact later
    | lookupError live nested error | lookupThrow live nested error =>
      rw [read,live]
      dsimp only
      rw [ite_eq_right nested,error]
      rfl

def dispatch (hooks : Proxies.Hooks S) (call : Calls S) (h : Heap S) (i : ObjectId)
    (k : Key) (receiver : Value) :=
  read hooks call k receiver h i h.nodes.length

theorem after_trap {o : Object} {v : Value}
    (live : hooks.link h i = .live goal owner)
    (ordinary : hooks.link h goal = .ordinary)
    (chosen : hooks.lookup h owner .read = (.normal (some fn),t))
    (returned : hooks.read t fn owner goal k receiver = (.normal v,u))
    (node : u.node goal = some o) :
    read hooks call k receiver h i (n+1) =
      Proxies.checked (Proxies.honorsRead v (o.own k)) u v := by
  rw [read,live]
  dsimp only
  rw [ite_eq_left ordinary,Proxies.read_normal live ordinary chosen returned node]

end JsProof.Objects.Tagging

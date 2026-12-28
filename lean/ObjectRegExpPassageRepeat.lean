import ObjectRegExpEntry

/-! ECMA-262 (2025) §22.2.2.3.1. The ordinary repeat budget uses
the remaining length. During chunked replay, substitute one upper
bound so a retry need not traverse every later literal. The resulting
matcher agrees with the original for arbitrary continuations. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpPassage
open ArraySearch (limit)
open RegExpCore (Pattern Code Cursor Matcher Continue Repeat compile compiled Before)

def padded (fold : Bool) : Pattern → Matcher
  | .seq p q => RegExpCore.sequence (padded fold p) (padded fold q)
  | .alt p q => RegExpCore.either (padded fold p) (padded fold q)
  | .group i p => RegExpCore.capture i (padded fold p)
  | .times lo hi greedy p =>
    (Repeat.mk (compile fold p) p.slots greedy).loop (lo + limit + 1) lo hi
  | p => compile fold p

theorem equal {x : Cursor} (p : Pattern) (small : x.rest.length ≤ limit) (k : Continue) :
    padded fold p x k = compile fold p x k := by
  induction p generalizing x k with
  | empty | one | position => rfl
  | group i p ih => exact ih small _
  | alt p q a b =>
    rw [padded,compile,RegExpCore.either,RegExpCore.either,a small,b small]
  | seq p q a b =>
    rw [padded,compile,RegExpCore.sequence,RegExpCore.sequence,a small]
    exact (compiled _ p).congruent _ _ _ fun _ before =>
      b (Nat.le_trans before.remaining small) k
  | times lo hi greedy p _ =>
    let r := Repeat.mk (compile fold p) p.slots greedy
    have enough : RegExpCore.budget lo x < lo + limit + 1 :=
      Nat.lt_succ_of_le (Nat.add_le_add_left small _)
    exact r.stable (compiled fold p) enough (Nat.lt_succ_self _) hi k

def tryAt (p : Code) (i : Nat) (s : Values.Text) :=
  padded p.fold p.pattern (RegExpCore.initial i s) some

theorem same_attempt {s : Values.Text} (p : Code) (i : Nat) (small : s.length ≤ limit) :
    tryAt p i s = p.attempt i s := equal p.pattern (x := RegExpCore.initial i s) small _

end JsProof.Objects.RegExpPassage

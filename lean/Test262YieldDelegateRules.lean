import Test262YieldDelegateProtocol

/-!
The phase height is sufficient for every response, including lookup
and call failures. The executable protocol and the finite relation
agree in both directions, with exactly the same events and final state.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldDelegate
open Values Objects

theorem unpack {m : Option α} {k : α → Option β} {r}
    (ok : (m >>= k) = some r) : ∃ x, m = some x ∧ k x = some r := by
  cases m with
  | none => cases ok
  | some a => exact ⟨a,rfl,ok⟩

theorem Phase.positive (p : Phase) : 0 < p.height := by
  cases p <;> exact Nat.zero_lt_succ _

theorem Phase.smaller {p response next} (ran : Phase.react p response = .continueAt next) :
    next.height < p.height := by
  cases response with
  | error => cases ran
  | ok v =>
    change p.advance v = .continueAt next at ran
    cases p with
    | method src =>
      rw [Phase.advance] at ran
      split at ran <;> cases ran
      exact Nat.lt_succ_self 5
    | acquire =>
      cases v <;> cases ran
      exact Nat.lt_succ_self 4
    | capture =>
      cases ran; exact Nat.lt_succ_self 3
    | select r q =>
      rw [Phase.advance] at ran
      split at ran
      · cases kind : q.method <;> rw [kind] at ran <;> cases ran
        exact (show 2 < 4 by decide)
      · cases ran; exact Nat.lt_succ_self 3
    | invoke =>
      cases v <;> cases ran
      exact Nat.lt_succ_self 2
    | complete =>
      rw [Phase.advance] at ran
      split at ran <;> cases ran
      exact Nat.lt_succ_self 1
    | value k _ => cases k <;> cases ran
    | closing =>
      rw [Phase.advance] at ran
      split at ran <;> cases ran
      exact Nat.lt_succ_self 1
    | cleanup => cases v <;> cases ran

inductive Trace (host : Host S) : S → Phase → Receipt S → Prop where
  | stop {h} {p : Phase} {answer t exit} :
    host h p.query = some (answer,t) → p.react answer = .stop exit →
    Trace host h p ⟨exit,t,[⟨p.query,answer⟩]⟩
  | step {h} {p : Phase} {answer a next r} :
    host h p.query = some (answer,a) → p.react answer = .continueAt next →
    Trace host a next r → Trace host h p (r.before ⟨p.query,answer⟩)

theorem drive_sound {host : Host S} {fuel h p r} (ok : drive host fuel h p = some r) :
    Trace host h p r := by
  induction fuel generalizing h p r with
  | zero => cases ok
  | succ n ih =>
    rw [drive] at ok
    obtain ⟨⟨response,a⟩,sent,ok⟩ := unpack ok
    change (match p.react response with
      | .stop x => some (Receipt.mk x a [⟨p.query,response⟩])
      | .continueAt nxt => do return (← drive host n a nxt).before ⟨p.query,response⟩) = some r at ok
    cases next : p.react response with
    | stop =>
      rw [next] at ok
      cases ok; exact .stop sent next
    | continueAt =>
      rw [next] at ok
      obtain ⟨_,ran,ok⟩ := unpack ok
      cases ok
      exact .step sent next (ih ran)

theorem Trace.run {host : Host S} {h p r} (tr : Trace host h p r) {n} (enough : p.height ≤ n) :
    drive host n h p = some r := by
  induction tr generalizing n with
  | @stop h p reply t exit hit done =>
    cases n with
    | zero => exact False.elim ((Nat.not_lt.mpr enough) p.positive)
    | succ n =>
      rw [drive,hit]
      change (match p.react reply with
        | .stop x => some (Receipt.mk x t [⟨p.query,reply⟩])
        | .continueAt nxt => do return (← drive host n t nxt).before ⟨p.query,reply⟩) = _
      rw [done]
  | @step h p reply a next r hit more _ ih =>
    cases n with
    | zero => exact False.elim ((Nat.not_lt.mpr enough) p.positive)
    | succ n =>
      have bound := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Phase.smaller more) enough)
      rw [drive,hit]
      change (match p.react reply with
        | .stop x => some (Receipt.mk x a [⟨p.query,reply⟩])
        | .continueAt nxt => do return (← drive host n a nxt).before ⟨p.query,reply⟩) = _
      rw [more]
      change (do return (← drive host n a next).before ⟨p.query,reply⟩) = _
      rw [ih bound]
      rfl

theorem transact_iff {host : Host S} {h p r} :
    transact host h p = some r ↔ Trace host h p r :=
  ⟨drive_sound,fun ok => ok.run (Nat.le_refl _)⟩

theorem Trace.unique {host : Host S} {h p r t} (a : Trace host h p r) (b : Trace host h p t) :
    r = t := Option.some.inj ((transact_iff.mpr a).symm.trans (transact_iff.mpr b))
end JsProof.Test262.YieldDelegate

import Test262TryReceiverBinding

/-!
Every successful IIFE ran its handler with the thrown function value, then selected the current binding. The bare call writes the global object even when the function came from obj.test. In the reassignment case the replacement controls the write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryReceiver
open TryCatch (World State V calls property key fetch write read enter accept accept_iff)
open GeneratorMeta (unpack repack)
open JsProof.Values (Text)

def Executed (p : Program) (w : World) : Prop :=
  ∃ t, TryCatch.Accepted p.attempt p.handler p.initial t ∧ p.finish t = some w

theorem run_iff {p : Program} {w} : p.run = some w ↔ Executed p w := by
  constructor
  · intro ok
    obtain ⟨_,hit,done⟩ := unpack ok
    exact ⟨_,accept_iff.mp hit,done⟩
  · rintro ⟨_,hit,done⟩
    exact repack (accept_iff.mpr hit) done

theorem attempt_throws {p : Program} {s r t}
    (hit : p.attempt s = some (r,t)) : ∃ v, r = .thrown v := by
  unfold Program.attempt at hit
  cases h : p.src with
  | localName =>
    rw [h] at hit
    obtain ⟨_,_,ok⟩ := unpack hit
    cases ok;exact ⟨_,rfl⟩
  | method =>
    rw [h] at hit
    obtain ⟨⟨_,_⟩,_,ok⟩ := unpack hit
    cases ok;exact ⟨_,rfl⟩
  | _ => rw [h] at hit;cases hit;exact ⟨_,rfl⟩

theorem Executed.target {p : Program} {w} (done : Executed p w) :
    ∃ thrown s a f body t u, p.attempt p.initial = some (.thrown thrown,s) ∧
      p.before (enter s [("e",thrown)]) = some a ∧
      fetch false "e" a = some f ∧ p.target f = some body ∧
      Objects.Set calls a 1 (key body.name) body.valueOf (.object 1) a.nodes.length
        (.normal true,t) ∧
      p.after t = some u ∧ p.finish (enter u s.extra.inside) = some w := by
  obtain ⟨t,⟨_,flow⟩,finish⟩ := done
  have h := flow
  obtain ⟨⟨r,s⟩,_,hit,_⟩ := h
  obtain ⟨v,rfl⟩ := attempt_throws hit
  obtain ⟨⟨_,_⟩,handler,restored⟩ := (TryFlow.caught_iff hit).mp flow
  obtain ⟨u,work,rfl⟩ := TryCatch.exit_iff.mp handler
  obtain ⟨a,init,work⟩ := unpack work
  obtain ⟨b,ran,work⟩ := unpack work
  obtain ⟨_,found,work⟩ := unpack work
  cases work
  cases restored
  obtain ⟨f,body,readE,selected,dispatched⟩ := invoked_iff.mp ran
  exact ⟨v,s,a,f,body,b,_,hit,init,readE,selected,(direct ..).mp dispatched,found,finish⟩

theorem from_method (first : Write) (expected : Text) :
    let p : Program := ⟨.method,first,expected⟩
    ∃ s, p.attempt p.initial = some (.thrown (.object 9),s) ∧
      property s (.object 2) "test" = some (.object 9) ∧
      fetch false "e" (enter s [("e",.object 9)]) = some (.object 9) :=
  ⟨_,rfl,rfl,rfl⟩

theorem reassigned (first later : Write) (expected : Text) :
    let p : Program := ⟨.replace later,first,expected⟩
    let start := enter p.initial [("e",.object 9)]
    ∃ a, fetch false "e" start = some (.object 9) ∧ p.before start = some a ∧
      fetch false "e" a = some (.object 10) ∧ property a (.object 2) "test" = some (.object 10) ∧
      p.target (.object 10) = some later :=
  ⟨_,rfl,rfl,rfl,rfl,rfl⟩

theorem rebound_body {first later : Write} {expected : Text} {w}
    (done : Executed ⟨.replace later,first,expected⟩ w) :
    ∃ a t, fetch false "e" a = some (.object 10) ∧
      Objects.Set calls a 1 (key later.name) later.valueOf (.object 1) a.nodes.length
        (.normal true,t) := by
  obtain ⟨_,_,a,_,_,t,_,attempt,before,found,target,set,_⟩ := done.target
  cases attempt
  obtain ⟨_,_,hit,readE,_,selected⟩ := reassigned first later expected
  cases Option.some.inj (hit.symm.trans before)
  cases Option.some.inj (readE.symm.trans found)
  cases Option.some.inj (selected.symm.trans target)
  exact ⟨_,_,readE,set⟩

end JsProof.Test262.TryReceiver

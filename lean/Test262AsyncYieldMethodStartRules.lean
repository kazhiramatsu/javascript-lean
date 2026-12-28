import Test262AsyncYieldMethodTransferRules

/-!
The empty-array adapter first wraps the sync iterator's result.
A manual iterator reads the delegate record before registering
the surrounding observer. Reservations use disjoint promise slots.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncYieldMethod
open Async (Outcome unitResult)

def free (f : Form) := nextSlot 0 (reserve f)

inductive Initial : Form → State → Ops → Prop
  | adapter :
      Initial .emptyArray {heap := emit (polluted []) .adapter}
        [.alloc,.alloc,.alloc,.alloc,.settle 3 unit,.on 3 .wrap,.on 2 .adapter,.on 0 .emptyDone]
  | delegate {form : Form} {s ops} : form ≠ .emptyArray →
      TransferJob {heap := realm form} (free form) 0 (start (realm form)) s ops →
      Initial form s (reserve form ++ ops ++ attach form)

theorem manual {form : Form} (ne : form ≠ .emptyArray) :
    launch form = (do
      let (s,ops) ← transfer {heap := realm form} (free form) 0 (start (realm form))
      pure (s,reserve form ++ ops ++ attach form)) := by
  cases form with
  | emptyArray => exact False.elim (ne rfl)
  | _ => rfl

theorem initial_iff {form s ops} : launch form = some (s,ops) ↔ Initial form s ops := by
  constructor
  · intro h
    by_cases empty : form = .emptyArray
    · subst form
      cases h
      exact .adapter
    · rw [manual empty] at h
      obtain ⟨⟨_,_⟩,ok,h⟩ := AsyncEdge.bind_some h
      cases h
      exact .delegate empty (transfer_iff.mp ok)
  · intro h
    cases h with
    | adapter => rfl
    | delegate ne step =>
      rw [manual ne,transfer_iff.mpr step]
      rfl

def handlers : Ops := [.on 3 (.check 4),.on 4 (.signal 5),.settle 1 unit]

inductive Caught (f : Nat) (s : State) : Method → State → Ops → Prop
  | leave : Caught f s .leave s (awaitValue f undef (.unwrapped 3) ++ handlers)
  | raise {t ops} : TransferJob s f 3 (issue s.heap .raise .undef) t ops →
      Caught f s .raise t (ops ++ handlers)

theorem caught_iff {op f s t ops} : caughtLater op f s = some (t,ops) ↔ Caught f s op t ops := by
  constructor
  · intro h
    cases op with
    | next => cases h
    | leave => cases h; exact .leave
    | raise =>
      rw [caughtLater] at h
      obtain ⟨⟨_,_⟩,ok,h⟩ := AsyncEdge.bind_some h
      cases h
      exact .raise (transfer_iff.mp ok)
  · intro h
    cases h with
    | leave => rfl
    | raise step =>
      rw [caughtLater,transfer_iff.mpr step]
      rfl

end JsProof.Test262.AsyncYieldMethod

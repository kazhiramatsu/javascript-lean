import JModelImmutableMachine
import FlowSeries
import FlowForInWalk
import Test262ForInOrder

/-!
Compile each mutation to an ordinary object operation. Retain the
post-heap only for a successful completion. Definition observes the
current own object and commits the validated descriptor to that slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ForInOrderSetup
open Test262 Test262.ForInOrder
open GeneratorMeta (Store)
open Flow.Linear (store Code fetch)
open AsyncMachine (Ends)

def install {A : Type} (send : Store → Option (Objects.Outcome Unit A)) (expect : A → Bool) :
    Code Store Unit := .read fun h => fetch (send h) fun
  | (.normal v,t) => if expect v then .write t (.done ()) else .blocked "operation refused"
  | _ => .blocked "abrupt operation"

def one : Change → Code Store Unit
  | .put k v => install (fun h => Objects.strictSet inert h 0 (.string k) v (.object 0) 3)
      (fun _ => true)
  | .remove k => install (fun h => Properties.delete h 0 (.string k)) id
  | .define k fields => .read fun h => fetch (h.node 0) fun o =>
      fetch (Objects.Properties.define o (.string k) fields) fun obj =>
        .write (h.setNode 0 obj) (.done ())
  | .attach => install (fun h => Objects.Prototypes.set h 0 (some 1)) id

theorem installed {A : Type} (send : Store → Option (Objects.Outcome Unit A))
    (expect : A → Bool) (h : Store) :
    store (install send expect) h = (send h >>= fun
      | (.normal v,t) => if expect v then some t else none
      | _ => none) := by
  rw [install,Flow.Linear.store_read,Flow.Linear.store_fetch]
  cases send h with
  | none => rfl
  | some pair =>
    obtain ⟨c,t⟩ := pair
    cases c with
    | normal v =>
      dsimp only [Bind.bind, Option.bind]
      cases expect v <;> rfl
    | _ => rfl

theorem changed (op : Change) (h : Store) : store (one op) h = change h op := by
  cases op with
  | put k v =>
    rw [one,installed,change,write]
    cases Objects.strictSet inert h 0 (.string k) v (.object 0) 3 with
    | none => rfl
    | some p =>
      obtain ⟨c,t⟩ := p
      cases c <;> rfl
  | define k d =>
    rw [one,Flow.Linear.store_read,Flow.Linear.store_fetch,change]
    cases h.node 0 with
    | none => rfl
    | some o =>
      dsimp only [Bind.bind, Option.bind]
      rw [Flow.Linear.store_fetch]; rfl
  | remove k =>
    rw [one,installed,change]
    cases Properties.delete h 0 (.string k) with
    | none => rfl
    | some p =>
      obtain ⟨c,t⟩ := p
      cases c with
      | normal b => cases b <;> rfl
      | _ => rfl
  | attach =>
    rw [one,installed,change]
    cases Objects.Prototypes.set h 0 (some 1) with
    | none => rfl
    | some p =>
      obtain ⟨c,t⟩ := p
      cases c with
      | normal b => cases b <;> rfl
      | _ => rfl

abbrev prepare := Flow.Series.compile one

theorem prepared {ops : List Change} {h t : Store} :
    Ends (prepare ops) h () t ↔ Prepared h ops t := by
  rw [Ends,Flow.Linear.store_trace,← prepared_iff]
  suffices store (prepare ops) h = applyAll h ops by rw [this]
  induction ops generalizing h with
  | nil => rfl
  | cons op ops ih =>
    rw [prepare,Flow.Series.compile,Flow.Linear.store_then,changed,applyAll]
    cases change h op with
    | none => rfl
    | some mid => exact ih (h := mid)

theorem joined {xs ys : List Change} {h t : Store} :
    Ends (prepare (xs ++ ys)) h () t ↔
      ∃ mid, Ends (prepare xs) h () mid ∧ Ends (prepare ys) mid () t :=
  Flow.Series.trace_append

end JsProof.JSCert.Registered.ForInOrderSetup

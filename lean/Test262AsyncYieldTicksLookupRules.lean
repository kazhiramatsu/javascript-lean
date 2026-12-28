import ObjectRules
import Test262AsyncYieldTicks
import Test262PromiseSpecTheorems
import Test262AsyncEdgeComplete

/-!
The promise assimilation step reads then on an object exactly once
per suspension. The returned heap contains the getter effects. Delegation
also reads the inner result's done and value in that order.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncYieldTicks
open Async (Outcome unitResult)

def Lookup (h : Store) (receiver : Nat) (property : String) (v : Objects.Value) (t : Store) :=
  Objects.Get call h receiver (GeneratorMeta.key property) (.object receiver) h.nodes.length
    (.normal v,t)

theorem read_iff {h receiver property v t} :
    read h receiver property v = some t ↔ Lookup h receiver property v t := by
  unfold Lookup
  rw [Objects.get_iff]
  constructor
  · intro ok
    unfold read at ok
    obtain ⟨⟨c,_⟩,found,ok⟩ := AsyncEdge.bind_some ok
    cases c with
    | normal x =>
      obtain ⟨_,eq,h⟩ := AsyncEdge.bind_some ok
      have same : x = v := of_decide_eq_true (AsyncEdge.guard_true eq)
      subst x
      cases h
      exact found
    | _ => cases ok
  · intro found
    rw [read,found]
    dsimp only [bind,Option.bind]
    rw [decide_eq_true (Eq.refl _)]
    rfl

inductive Prepare (s : Store) : Async.Value → Store → Prop
  | scalar {x} : Prepare s (.scalar x) s
  | object {id h} : Lookup s id "then" .undef h → Prepare s (.object id) h

theorem prepare_iff {s v h} : prepare s v = some h ↔ Prepare s v h := by
  constructor
  · intro p
    cases v with
    | scalar => cases p; exact .scalar
    | object => exact .object (read_iff.mp p)
    | _ => cases p
  · intro p
    cases p with
    | scalar => rfl
    | object x => exact read_iff.mpr x

inductive Suspend (fresh : Nat) (action : Await) (v : Async.Value) (s : State) :
    State → Ops → Prop
  | wait {h} : Prepare s.heap v h → Suspend fresh action v s {s with heap := h}
      [.alloc,.settle fresh (.fulfilled v),.on fresh (.resume action)]

theorem suspend_iff {fresh action v s t ops} :
    suspend fresh action v s = some (t,ops) ↔ Suspend fresh action v s t ops := by
  constructor
  · intro ok
    obtain ⟨_,entry,ok⟩ := AsyncEdge.bind_some ok
    cases ok
    exact .wait (prepare_iff.mp entry)
  · rintro ⟨h⟩
    rw [suspend,prepare_iff.mpr h]
    rfl

inductive ReadResult (s : State) : Bool → Store → Async.Value → Prop
  | plain : ReadResult s false s.heap (num 123)
  | delegated {h t} : Lookup s.heap 2 "done" (.primitive (.flag false)) h →
      Lookup h 2 "value" .undef t → ReadResult s true t undef

theorem firstValue_iff {s d t v} : firstValue s d = some (t,v) ↔ ReadResult s d t v := by
  constructor
  · intro ok
    cases d with
    | false => cases ok; exact .plain
    | true =>
      change (innerValue s.heap >>= _) = _ at ok
      obtain ⟨_,readBoth,h⟩ := AsyncEdge.bind_some ok
      cases h
      obtain ⟨_,x,y⟩ := AsyncEdge.bind_some readBoth
      exact .delegated (read_iff.mp x) (read_iff.mp y)
  · intro step
    cases step with
    | plain => rfl
    | delegated a b =>
      rw [firstValue,innerValue,read_iff.mpr a]
      dsimp only [bind,Option.bind]
      rw [read_iff.mpr b]
      rfl

end JsProof.Test262.AsyncYieldTicks

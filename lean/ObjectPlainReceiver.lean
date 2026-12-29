import ObjectRules

/-!
Ordinary base construction with newTarget equal to the callee and an
object-valued prototype. The body only assigns this[k] = v and falls
through. An inherited setter can update both the heap and private
state. Missing prototypes, failures and abrupt completions do not
witness a successful construction.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.PlainReceiver

def prototype : Key := .string [112,114,111,116,111,116,121,112,101]

variable {S : Type}

def wrote (call : Calls S) (h : Heap S) (i : ObjectId) (k : Key) (v : Value)
    (fuel : Nat) : Option (Heap S) := do
  let (.normal true,t) ← set call h i k v (.object i) fuel | none
  return t

def build (call : Calls S) (h : Heap S) (ctor : ObjectId) (k : Key) (v : Value)
    (fuel : Nat) : Option (ObjectId × Heap S) := do
  let (.normal (.object proto),s) ← get call h ctor prototype (.object ctor) fuel | none
  let (i,t) := s.allocate {prototype := some proto}
  let u ← wrote call t i k v fuel
  return (i,u)

inductive Built (call : Calls S) (h : Heap S) (ctor : ObjectId)
    (k : Key) (v : Value) (fuel : Nat) : ObjectId → Heap S → Prop where
  | intro {proto s i t u} :
      Get call h ctor prototype (.object ctor) fuel (.normal (.object proto),s) →
      s.allocate {prototype := some proto} = (i,t) →
      s.node i = none →
      Set call t i k v (.object i) fuel (.normal true,u) →
      Built call h ctor k v fuel i u

variable {call : Calls S} {h u : Heap S} {ctor i fuel : Nat} {k : Key} {v : Value}

theorem wrote_iff :
    wrote call h i k v fuel = some u ↔ Set call h i k v (.object i) fuel (.normal true,u) := by
  constructor
  · intro ok
    unfold wrote at ok
    cases ran : set call h i k v (.object i) fuel with
    | none => rw [ran] at ok; cases ok
    | some out =>
      obtain ⟨ans,t⟩ := out
      rw [ran] at ok
      cases ans with
      | normal b =>
        cases b with
        | false => cases ok
        | true =>
          have h' : t = u := Option.some.inj ok
          subst t
          exact set_iff.mpr ran
      | _ => cases ok
  · intro step
    unfold wrote
    rw [set_iff.mp step]
    rfl

theorem build_iff :
    build call h ctor k v fuel = some (i,u) ↔ Built call h ctor k v fuel i u := by
  constructor
  · intro ok
    unfold build at ok
    cases ran : get call h ctor prototype (.object ctor) fuel with
    | none => rw [ran] at ok; cases ok
    | some out =>
      obtain ⟨ans,s⟩ := out
      rw [ran] at ok
      cases ans with
      | normal x =>
        cases x with
        | object proto =>
          let o : Object := {prototype := some proto}
          change ((wrote call (s.allocate o).2 (s.allocate o).1 k v fuel).bind
            fun t => some ((s.allocate o).1,t)) = some (i,u) at ok
          cases write : wrote call (s.allocate o).2 (s.allocate o).1 k v fuel with
          | none => rw [write] at ok; cases ok
          | some last =>
            rw [write] at ok
            cases Option.some.inj ok
            exact .intro (get_iff.mpr ran) rfl (s.allocate_fresh o) (wrote_iff.mp write)
        | _ => cases ok
      | _ => cases ok
  · intro step
    cases step with
    | @intro proto s i t u read fresh _ write =>
      unfold build
      rw [get_iff.mp read]
      let o : Object := {prototype := some proto}
      change ((wrote call (s.allocate o).2 (s.allocate o).1 k v fuel).bind
        fun t => some ((s.allocate o).1,t)) = some (i,u)
      rw [fresh]
      change ((wrote call t i k v fuel).bind fun t => some (i,t)) = some (i,u)
      rw [wrote_iff.mpr write]
      rfl

end JsProof.Objects.PlainReceiver

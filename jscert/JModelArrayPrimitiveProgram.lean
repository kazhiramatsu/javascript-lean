import JModelArrayPrimitiveCall

/-!
Compile the two ways of using the object as a key and the length
assignment. Only the normal key result opens a read or write. For a
write the search starts in the heap returned by the conversion.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayPrimitiveVM
open Flow Objects Arrays
open Flow.Linear (effect machine effect_of_implements)
open Test262 ArrayPrimitive
open Test262.GeneratorMeta (V)
open Test262.TypedPrimitiveComposition (after after_effect)
open ArrayLengthVM (Run run_iff)
open Values (Text Number)
variable {m : Methods} {h t : Memory} {v : V} {a : Operation} {out : Answer}

def asKey (m : Methods) : Job Text :=
  PatternActions.text (hooks m) (ops m).numbers rhs

theorem key_effect (m : Methods) (h : Memory) :
    effect (asKey m) h = Strings.toText (ops m).numbers h rhs :=
  effect_of_implements (PatternActions.text_iff (ops := (ops m).numbers) (models m) rhs) _

theorem key_iff {r : Outcome EventLog Text} :
    Run (asKey m) (initial m) r ↔ ComputedKey m r := by
  rw [ArrayLengthVM.run_iff,key_effect,Strings.toText,Strings.coerce_iff]
  rfl

def asNumber (m : Methods) : Job Number :=
  PatternActions.number (hooks m) (ops m).numbers rhs

theorem number_iff {r : Outcome EventLog Number} :
    Run (asNumber m) h r ↔ SetLength.Converted (ops m).numbers rhs h r := by
  rw [ArrayLengthVM.run_iff,asNumber,effect_of_implements
    (PatternActions.number_iff (ops := (ops m).numbers) (models m) rhs)]
  exact Strings.coerce_iff

def store (v : V) (name : Text) : Job V :=
  .read fun h => Linear.insist (decide (h.node receiver = some fresh))
    ((OrdinaryAccess.lookup receiver (.string name) h.nodes.length).bind fun
      | none =>
        let result := writeElement fresh 0 true (.string name) v
        Linear.insist result.1 (.write (h.setNode receiver result.2) (.done (.normal v)))
      | some _ => .blocked "property already exists")

theorem store_iff {name : Text} : Run (store v name) h out ↔ Written v name h out := by
  rw [ArrayLengthVM.run_iff,store,effect]
  by_cases node : h.node receiver = some fresh
  · rw [decide_eq_true node,Linear.insist,ite_eq_left rfl,Linear.sequence,
        effect_of_implements (OrdinaryAccess.lookup_iff _ _ _),Written,Objects.search_iff,
        and_iff_right node]
    cases Objects.search h receiver (.string name) h.nodes.length with
    | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad.1⟩
    | some found =>
      cases found with
      | some hit => exact ⟨fun bad => (by cases bad),fun bad => by cases bad.1⟩
      | none =>
        rw [and_iff_right rfl]
        dsimp only [Option.map,Option.bind]
        cases writeElement fresh 0 true (.string name) v with
        | mk accepted next =>
          cases accepted with
          | false => exact ⟨fun bad => (by cases bad),fun ⟨_,bad,_⟩ => by cases bad⟩
          | true =>
            constructor
            · intro ok
              exact ⟨_,rfl,(Option.some.inj ok).symm⟩
            · rintro ⟨o,done,rfl⟩
              cases done
              rfl
  · rw [decide_eq_false node]
    exact ⟨fun bad => (by cases bad),fun bad => False.elim (node bad.1)⟩

theorem store_effect (v : V) (s : Text) (h : Memory) :
    effect (store v s) h = write v s h := by
  cases ran : write v s h with
  | some out => exact run_iff.mp (store_iff.mpr (write_iff.mp ran))
  | none =>
    cases actual : effect (store v s) h with
    | none => rfl
    | some out =>
      have bad := write_iff.mpr (store_iff.mp (run_iff.mpr actual))
      cases ran.symm.trans bad

def length (m : Methods) : Job V :=
  (ArrayLengthWrite.set (hooks m) (ops m) receiver rhs).bind fun status =>
    .action (fun h => reported (status,h)) "refused length assignment"

theorem length_effect (m : Methods) : effect (length m) (initial m) = assign m := by
  rw [length,Linear.sequence,ArrayLengthWrite.set_effect (ops := ops m) (models m),assign]
  apply Linear.continue_eq
  rintro ⟨status,u⟩
  exact Linear.action _ _ _

def step (m : Methods) : Operation → Job V
  | .readKey => after (asKey m) fun name => get receiver (.string name) (.object receiver)
  | .assignKey d => after (asKey m) (store (.primitive d))
  | .assignLength => length m

theorem step_effect (m : Methods) (a : Operation) :
    effect (step m a) (initial m) = execute m a := by
  cases a with
  | assignLength => exact length_effect m
  | assignKey d => exact after_effect (key_effect m _) (store_effect (.primitive d))
  | readKey => exact after_effect (key_effect m _) (fun _ _ => gets _ _ _ _)

theorem step_iff : Run (step m a) (initial m) out ↔ Executed m a out := by
  rw [ArrayLengthVM.run_iff,step_effect,execute_iff]

end JsProof.JSCert.Registered.ArrayPrimitiveVM

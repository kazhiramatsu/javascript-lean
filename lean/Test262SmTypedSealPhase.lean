import Test262SmTypedSealSlots

/-!
After prevention, every nonempty receiver fails the integrity test at index zero. An empty receiver must still visit b. Failure on the first typed index leaves b intact and prevents the later c assignment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSeal
open Objects
open Objects.Integrity (Ops Level Mutation Task close ordinary)
open Objects.Properties (Fields)
open TypedArrays (Witness Capacity)
open TypedArrays.Extensibility (Backing)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView defineIndexed)
open Assign (indexKey)
open Values (Number Text)
open GeneratorMeta (key str num flag V)

open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open SmClassEnvironments (throws)
open SmSuperSpread (number dots)
open SmTypedLoop (Visits Completed drain Literal)
open SmTypedHook (layout bytesOf width)
open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open TypedArrayStates (targetId bufferId)
open SmTypedFixed (allocated changed localView local_node backing snap ops count)

open Objects.DataViews (Bytes)
open FunctionNew (deny)
open TypedCtorNew (fresh view nodes)

open SmTypedFixed (Created)
variable {a : Snapshot} {s : Phase}

def holds (s : Phase) (n : Nat) (l : Level) :=
  s.locked && decide (n = 0) &&
    match encoded s.field with | none => true | some d => Integrity.passes l d

theorem extension (a : Snapshot) (s : Phase) :
    (ops a backing).extensible (store s) targetId = some (.normal (!s.locked),store s) := by
  dsimp only [ops,ordinary]
  rw [node];dsimp only [Option.bind,Bind.bind]
  rw [(kept s).2.2]
  rfl

theorem own_b (id : a.record.id = targetId) (s : Phase) :
    (ops a backing).own (store s) targetId (key "b") =
      some (.normal (encoded s.field),store s) := by
  have found : TypedArrayIndex.inspect a (store s) (key "b") = some (encoded s.field) := by
    rw [← (kept s).1]
    exact TypedArrayIndex.own_iff.mpr
      (.ordinary (TypedArrayIndex.classified_iff.mp b_ordinary) (by rw [id]; exact node s))
  dsimp only [ops]
  rw [id,ite_eq_left (show (targetId == targetId) = true from Nat.beq_refl _)]
  change SmTypedFixed.own a _ _ = _
  rw [SmTypedFixed.own,found]
  rfl

theorem empty (id : a.record.id = targetId) (zero : count a = 0) (f : Field) (l : Level) :
    let s := Phase.mk true f
    Integrity.run (ops a backing) (store s) targetId (.check l) =
      some (.normal (holds s 0 l),store s) := by
  let z := Phase.mk true f
  have slot : (store z).node a.record.id = some (obj z) := id.symm ▸ node z
  have order := SmTypedFixed.enumerated slot backing
  rw [TypedArrays.Keys.plan,show a.record.length.getD 0 = 0 from zero] at order
  have off : (ops a backing).extensible (store z) a.record.id =
      some (.normal false,store z) := by rw [id]; exact extension a z
  have step := SmTypedFixed.check_after off order l
  rw [id] at step
  dsimp only
  rw [step]
  cases f
  · rfl
  all_goals
    change Integrity.walk _ _ _ _ [key "b"] = _
    rw [Integrity.walk,Integrity.visit,own_b id]
    cases l <;> rfl

theorem tested (id : a.record.id = targetId) (s : Phase) (l : Level) :
    Integrity.run (ops a backing) (store s) targetId (.check l) =
      some (.normal (holds s (count a) l),store s) := by
  cases s with
  | mk locked f =>
    cases locked with
    | false => exact Integrity.extensible_stops (extension a ⟨false,f⟩) l
    | true =>
      cases eq : count a with
      | zero => exact empty id eq f l
      | succ n =>
        have slot := node ⟨true,f⟩
        rw [← id] at slot
        have ok := SmTypedFixed.nonempty (SmTypedFixed.count_iff.mp eq) slot backing l
        rw [id] at ok
        exact ok

theorem prevented (id : a.record.id = targetId) (fixed : SmTypedFixed.Fixed a backing)
    (s : Phase) :
    Mutation.run (ops a backing) (store s) targetId .prevent =
      some (.normal (.object targetId),store (stop s)) := by
  have slot := node s
  rw [← id] at slot
  have no := (SmTypedFixed.closed slot fixed).1
  rw [id,closed_node] at no
  rw [Mutation.run,no]
  rfl

theorem refused (id : a.record.id = targetId) (fixed : SmTypedFixed.Fixed a backing)
    (yes : 0 < count a) (s : Phase) (l : Level) :
    Mutation.run (ops a backing) (store s) targetId (.set l) =
      some (.typeError,store (stop s)) := by
  cases eq : count a with
  | zero => rw [eq] at yes; exact False.elim (Nat.lt_irrefl _ yes)
  | succ n =>
    have slot := node s
    rw [← id] at slot
    have result := (SmTypedFixed.refused_with_state
      (SmTypedFixed.count_iff.mp eq) slot fixed l).1
    rw [id,closed_node] at result
    exact result

theorem failure_before_b (id : a.record.id = targetId) (fixed : SmTypedFixed.Fixed a backing)
    (yes : 0 < count a) (l : Level) :
    Mutation.run (ops a backing) (store extra) targetId (.set l) =
      some (.typeError,store (stop extra)) ∧
    ((store (stop extra)).node targetId).bind (·.own (key "b")) = some added ∧
    write (stop extra) (key "c") (num 15) = some (.typeError,store (stop extra)) :=
  ⟨refused id fixed yes extra l,by rw [node];rfl,no_new .mutable⟩

end JsProof.Test262.SmTypedSeal

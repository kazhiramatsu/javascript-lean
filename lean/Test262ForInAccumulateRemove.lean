import Test262ForInEvalLaws
import Test262ForInEvalSearch
import Test262ForInOrderSetup

/-!
The helper enumerates the same object and removes names beginning
with "b". A deletion precedes the ordinary property read in the outer
body. Model direct creation and Object.create(null) plus assignments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInAccumulate
open JsProof.Values (Text)
open JsProof.Objects (Heap)
open GeneratorMeta (ascii key str)
open ForOf.Lexical (num)
open ForInReturn (Trace Body Outcome)
open ForInEval (visit State fetch)
open Objects.ForIn (start)

def aa := ascii "aa"
def ba := ascii "ba"
def ca := ascii "ca"
def letter := ascii "b"

def startsAtZero (k : Text) := Objects.Strings.Occurrence.test k letter 0

theorem startsAtZero_iff {k} :
    startsAtZero k = true ↔ Objects.Strings.Occurrence.first k letter 0 = some 0 := by
  rw [startsAtZero,Objects.Strings.Occurrence.test_iff,
    Objects.Strings.Occurrence.first_iff (Nat.zero_le _)]
  exact ⟨fun hit => ⟨Nat.le_refl _,hit,fun _ _ tiny =>
    False.elim (Nat.not_lt_zero _ tiny)⟩,fun h => h.2.1⟩

def deleteKey : Objects.ForIn.Body State := fun k h => do
  if startsAtZero k then
    let (.normal true,t) ← Properties.delete h 0 (.string k) | none
    pure t
  else pure h

def erase (h : Heap State) := Objects.ForIn.run deleteKey 7 h (start 0)

def deleting : Body State := fun k h => do
  let (_,t) ← erase h
  visit 0 true k t

def original (plain : Bool) :=
  let parent := if plain then some 1 else none
  ForInOrder.literal {prototype := parent}
    [(aa,num 1),(ba,num 2),(ca,num 3)]

def before (plain : Bool) (s : State) : Heap State :=
  ⟨[original plain,{}],s⟩

def reduced (plain : Bool) (s : State) :=
  (before plain s).setNode 0 ((original plain).erase (.string ba))

def setup (plain : Bool) : Option (Heap State) := do
  if plain then pure (before true {})
  else
    let h : GeneratorMeta.Store := ⟨[{},{}],()⟩
    let h ← ForInOrder.write h aa (num 1)
    let h ← ForInOrder.write h ba (num 2)
    let h ← ForInOrder.write h ca (num 3)
    pure ⟨h.nodes,{}⟩

theorem prepared (plain) : setup plain = some (before plain {}) := by
  cases plain <;> rfl

theorem removal (plain : Bool) (s : State) :
    Properties.delete (before plain s) 0 (.string ba) = some (.normal true,reduced plain s) ∧
    (reduced plain s).node 0 = some ((original plain).erase (.string ba)) ∧
    ((original plain).erase (.string ba)).own (.string ba) = none :=
  Properties.delete_present (o := original plain) (d := .fresh (num 2)) rfl rfl rfl

theorem first_call (plain : Bool) (s : State) :
    erase (before plain s) = some ([aa,ba,ca],reduced plain s) := by
  cases plain <;> rfl

theorem later_call (plain : Bool) (s : State) :
    erase (reduced plain s) = some ([aa,ca],reduced plain s) := by
  cases plain <;> rfl

end JsProof.Test262.ForInAccumulate

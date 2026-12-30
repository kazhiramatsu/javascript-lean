import Test262SmClassEnvironmentsLookup

/-!
The selected constructor has its own method. A different class owns a method that would throw. Former and current constructors occupy distinct slots. A separate check updates an outer binding while the original object remains reachable through the saved name and the captured class name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassEnvironments
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open GeneratorMeta (fn)

abbrev method := key "method"

def staticSlot (i : Nat) := Descriptor.data (.object i) true false true
def updated (name : String) (p i : Nat) :=
  (TargetSuper.constructor name 0 1 p).put method (staticSlot i)

def memory (x y : String) :=
  let h := (classes x y).allocate (fn 1 "method" 0)
  let t := h.2.allocate (fn 1 "method" 0)
  (t.2.setNode 5 (updated x 4 8)).setNode 7 (updated y 6 9)

structure Installed (x y : String) : Prop where
  pair : PairReady x y
  global : Properties.Applied (TargetSuper.constructor x 0 1 4) method
    (.full (staticSlot 8)) (updated x 4 8)
  localMethod : Properties.Applied (TargetSuper.constructor y 0 1 6) method
    (.full (staticSlot 9)) (updated y 6 9)
  old : Get deny (memory x y) 5 method (.object 5) 1 (.normal (.object 8),memory x y)
  current : Get deny (memory x y) 7 method (.object 7) 1 (.normal (.object 9),memory x y)

theorem installedBoth (x y : String) : Installed x y :=
  ⟨pairReady ..,Properties.define_iff.mp rfl,Properties.define_iff.mp rfl,
    get_iff.mpr rfl,get_iff.mpr rfl⟩

inductive Answer where | raised (message : Text) | returned (v : V)

def invoke (s : Shadow) (i : Nat) : Option Answer :=
  match i with
  | 8 => some (.raised s.message)
  | 9 => some (.returned (num s.value))
  | _ => none

def dispatchAt (s : Shadow) : Option Answer := do
  let (.object i) ← Defaults.lookup s.used (scope s.name s.existing) | none
  let t := memory s.existing s.name
  let some (.normal (.object fnId),_) := Objects.get deny t i method (.object i) 1 | none
  invoke s fnId

theorem chosen {s : Shadow} (here : s.used = s.name) :
    dispatchAt s = some (.returned (num s.value)) := by
  unfold dispatchAt
  rw [here,(pairReady _ _).own];rfl

theorem fallback {s : Shadow} (old : s.used = s.existing) (diff : s.existing ≠ s.name) :
    dispatchAt s = some (.raised s.message) := by
  unfold dispatchAt
  rw [old,(pairReady _ _).ancestor diff];rfl

def Shadowed (s : Shadow) :=
  s.used = s.name ∧ Installed s.existing s.name ∧ Dispatch s.name .test ∧
    dispatchAt s = some (.returned (num s.value)) ∧ num s.value = num s.expected

def Shadow.ok (s : Shadow) := decide (s.used = s.name) && decide (num s.value = num s.expected)

theorem shadow_iff {s} : Shadow.ok s = true ↔ Shadowed s := by
  rw [Shadow.ok,Bool.and_eq_true_iff,decide_eq_true_iff,decide_eq_true_iff]
  exact ⟨fun valid => ⟨valid.1,installedBoth ..,dispatched ..,chosen valid.1,valid.2⟩,
    fun ok => ⟨ok.1,ok.2.2.2.2⟩⟩

def original (s : Alias) : ClassBindings.State :=
  ((inner s.className).put s.className .constructor).put s.saved .constructor

def Rebound (s : Alias) :=
  let h := original s
  let v := replacement s.updated
  let t := h.put s.className (.scalar v)
  Dispatch s.className .saved ∧ s.className ≠ s.saved ∧
    h.set .outside s.className (.scalar v) = some (.value (.scalar .undef),t) ∧
    t.get .outside s.className = some (.value (.scalar (replacement s.expected))) ∧
    t.outside s.saved = some .constructor ∧
    (ClassBindings.Closure.mk .inside (.read s.className)).invoke t = some (.value .constructor,t)

theorem rebound {s : Alias} (separate : s.className ≠ s.saved)
    (value : replacement s.updated = replacement s.expected) : Rebound s := by
  have old : (original s).outside s.className = some .constructor := by
    rw [original,ClassBindings.State.there _ separate,ClassBindings.State.here]
  have chain := independent (s:=original s) rfl rfl old (replacement s.updated)
  have keep : ((original s).put s.className (.scalar (replacement s.updated))).outside s.saved =
      some .constructor := by
    rw [ClassBindings.State.there _ (Ne.symm separate),original,ClassBindings.State.here]
  refine ⟨dispatched ..,separate,chain.1,?_,keep,chain.2.2.1⟩
  rw [← value]
  generalize replacement s.updated = v
  have e := (original s).here s.className (.scalar v)
  rw [ClassBindings.State.get,e];rfl

end JsProof.Test262.SmClassEnvironments

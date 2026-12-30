import Test262AwaitOrderData

/-!
The inherited Promise.prototype.then is writable. Ordinary assignment creates a fresh own property, preserving the constructor and the inherited method itself. The projection keeps the native promise brand separate from an ordinary thenable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AwaitOrder
open JsProof.Objects
open JsProof.Values (Datum Number Text)
open GeneratorMeta (V key num)
open Async (unitResult)
open AsyncEdge (World bind_some guard_true)
open AwaitReaction (numeric receiver resolve suspend dispatch)
open AwaitReaction.Deferred (Batch Driver Execution)

open FunctionNew (Store deny)
open GeneratorMeta (fn hidden link)
open AwaitReaction (Member)

def thenKey := key "then"
def ctorKey := key "constructor"

def prototype : Object :=
  {prototype := some 0, properties := [hidden "constructor" (.object 4) true,
    hidden "then" (.object 6) true]}
def original : Object := {prototype := some 5}
def patched : Object := original.put thenKey (.fresh (.object 9))

def built : Store :=
  let h := (FunctionNew.start.allocate (fn 1 "Promise" 1 [link 5 false])).2
  let h := (h.allocate prototype).2
  let h := (h.allocate (fn 1 "then" 2)).2
  let h := (h.allocate original).2
  (FunctionNew.ordinary h "" 0).2

def changed := built.setNode 7 patched

def Patched :=
  built.node 7 = some original ∧ original.own thenKey = none ∧
  Get deny built 7 thenKey (.object 7) 2 (.normal (.object 6),built) ∧
  Objects.Set deny built 7 thenKey (.object 9) (.object 7) 2 (.normal true,changed) ∧
  changed.node 7 = some patched ∧
  patched.own thenKey = some (.fresh (.object 9)) ∧
  changed.node 9 = some (FunctionNew.ordinaryFunction "" 0 8) ∧
  Get deny changed 7 ctorKey (.object 7) 2 (.normal (.object 4),changed) ∧
  Get deny changed 5 thenKey (.object 5) 1 (.normal (.object 6),changed)

theorem installed : Patched :=
  ⟨rfl,rfl,get_iff.mpr rfl,set_iff.mpr rfl,rfl,rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

/-- Reuse a same-constructor native promise. A separate ordinary object
with the same method name takes the deferred path. -/
theorem bypass (n : Nat) (label : Text) :
    Patched ∧ resolve (Mode.patched n label).request = .now (.fulfilled (numeric n)) ∧
    ∀ (K : Type) (id : Nat) (run : Nat → AwaitReaction.Handler → K) (resume : K),
      suspend id run resume (Mode.patched n label).request =
        [.sync [.alloc,.settle id (.fulfilled (numeric n)),.on id resume]] :=
  ⟨installed,rfl,fun _ _ _ _ => rfl⟩

def plain : Object := {prototype := some 0}
def slot := Member.callable .increment
def withoutMethod := slot.store.setNode 4 plain

def Ordinary :=
  withoutMethod.node 4 = some plain ∧
  Objects.Set deny withoutMethod 4 thenKey (.object 5) (.object 4) 2 (.normal true,slot.store) ∧
  Get deny slot.store 4 thenKey (.object 4) 1 (.normal (.object 5),slot.store) ∧
  slot.store.node 5 = some (FunctionNew.ordinaryFunction "" 2 6)

theorem installed_ordinary : Ordinary :=
  ⟨rfl,set_iff.mpr rfl,get_iff.mpr rfl,rfl⟩

theorem checked_then (label : Text) (tail : List Text) :
    Ordinary ∧ resolve (Mode.counter label tail).request = .later .increment :=
  ⟨installed_ordinary,rfl⟩

def Prepared : Mode → Prop
  | .counter .. => Ordinary
  | .patched .. => Patched
  | .synchronous .. => True

theorem prepared (m : Mode) : Prepared m := by
  cases m with
  | counter => exact installed_ordinary
  | patched => exact installed
  | synchronous => trivial

end JsProof.Test262.AwaitOrder

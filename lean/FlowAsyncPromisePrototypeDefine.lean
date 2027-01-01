import FlowAsyncPromisePrototypeHeap
import Test262AsyncPromisePrototypeHook

/-!
Installation uses validation and the array-specific property definition
for accessors. The ordinary write used to install a method is a
different operation. Deletion requires configurability in this profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromisePrototypeComposition
open AsyncPromisePrototype
open PromiseMethod (World Job)
open AsyncPromiseOrder (State Group)
open Flow.Linear (Code effect store machine expansion fetch insist)


def define (k : Objects.Key) (d : Objects.Properties.Fields) : Code Heap Unit :=
  insist (k != Objects.Assign.lengthKey) <| .read fun h =>
    fetch (h.node proto) fun obj =>
      fetch (Objects.Arrays.lengthOf obj) fun size =>
        fetch (Objects.Properties.validate obj.extensible (obj.own k) d) fun descriptor =>
          fetch (Objects.Arrays.defineSlot obj size.1 size.2 k descriptor) fun replacement =>
            .write (h.setNode proto replacement) (.done ())

theorem define_eq (k : Objects.Key) (d : Objects.Properties.Fields) (h : Heap) :
    store (define k d) h = AsyncPromisePrototype.define h k d := by
  rw [define,AsyncPromisePrototype.define]
  cases (k != Objects.Assign.lengthKey) with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl,Flow.Linear.store_read,Flow.Linear.store_fetch]
    dsimp only [guard,Option.pure_def,Option.bind_eq_bind,Option.bind]
    cases h.node proto with
    | none => rfl
    | some obj =>
      dsimp only
      rw [Flow.Linear.store_fetch]
      cases Objects.Arrays.lengthOf obj with
      | none => rfl
      | some size =>
        dsimp only [Option.bind_eq_bind,Option.bind]
        rw [Flow.Linear.store_fetch]
        cases Objects.Properties.validate obj.extensible (obj.own k) d with
        | none => rfl
        | some desc =>
          dsimp only [Option.bind_eq_bind,Option.bind]
          rw [Flow.Linear.store_fetch]; rfl

def protect := define zero {setter := some (some setter)}

theorem protect_eq (h : Heap) : store protect h = installSetter h := define_eq ..

def install : Hook → Code Heap Unit
  | .get => define thenKey {getter := some (some getter),configurable := some true}
  | .call => (write proto thenKey (.object method) 1).bind fun
    | .normal true => .done ()
    | _ => .blocked "then assignment failed"

theorem install_eq (x : Hook) (h : Heap) : store (install x) h = x.install h := by
  cases x with
  | get => exact define_eq ..
  | call =>
    rw [install,Flow.Linear.store_bind,write_eq,Hook.install,writeMethod]
    cases Objects.set calls h proto thenKey (.object method) (.object proto) 1 with
    | none => rfl
    | some pair => rcases pair with ⟨⟨_|_⟩|_|_,_⟩ <;> rfl

def erase : Code Heap Unit :=
  .read fun h =>
    fetch (h.node proto) fun obj =>
      fetch (obj.own thenKey) fun d =>
        insist d.configurable (.write (h.setNode proto (obj.erase thenKey)) (.done ()))

theorem erase_eq (h : Heap) : store erase h = removeThen h := by
  rw [erase,Flow.Linear.store_read,Flow.Linear.store_fetch,removeThen]
  cases h.node proto with
  | none => rfl
  | some obj =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.store_fetch]
    cases obj.own thenKey with
    | none => rfl
    | some d =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      cases d.configurable <;> rfl

end JsProof.Test262.AsyncPromisePrototypeComposition

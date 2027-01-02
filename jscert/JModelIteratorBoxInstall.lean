import JModelIteratorBoxStart
import JModelIteratorPropertyAccess

/-!
Install the numeric iterator by ordinary Set. A primitive receiver and its explicit wrapper have different identities. Each successful wrapper allocation remembers the exact primitive value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorBoxing
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorBox.Driver (Actions driver)
open IteratorTrace (Cell Memory data)
open IteratorStream (iteratorKey)
open GeneratorMeta (V)
open IteratorPlan (Method staticRead iterProto iterCtor)
open IteratorBox (Literal initial Probe NumberTest actions numberProto numberEntries)
open IteratorBox.Driver (core context)
open IteratorFrom (cfg stringFn stringProto func)
open IteratorStream (Source)
open IteratorTrace (localValue setLocal)
open GeneratorMeta (key)

def install : Code Memory Unit :=
  (IteratorProperty.assign (IteratorFrom.call {}) numberProto iteratorKey (.object numberEntries)).bind fun
    | .normal true => .done ()
    | _ => .blocked "failed to install iterator method"

theorem install_eq (h : Memory) : store install h = IteratorBox.install h := by
  rw [install,store_bind,IteratorProperty.assign_eq,IteratorBox.install]
  apply continue_eq
  rintro ⟨r,t⟩
  cases r with
  | normal ok => cases ok <;> rfl
  | _ => rfl

def construct (x : Literal) : Code Memory V :=
  fetch (Assign.wrapper IteratorBox.prototype (.primitive x.value)) fun obj => .read fun h =>
    let (i,t) := h.allocate obj
    .write {t with extra := IteratorBox.remember h.extra i (.primitive x.value)} (.done (.object i))

theorem construct_eq (x : Literal) (h : Memory) :
    effect (construct x) h = IteratorBox.construct h x := by
  rw [construct,Flow.Linear.lookup,IteratorBox.construct,IteratorBox.box,Assign.freshBox]
  cases Assign.wrapper IteratorBox.prototype (.primitive x.value) <;> rfl

theorem constructed {x : Literal} {h t : Memory} {v : V} (ran : Ends (construct x) h v t) :
    ∃ i o, v = .object i ∧ Assign.wrapper IteratorBox.prototype (.primitive x.value) = some o ∧
      h.node i = none ∧ t.node i = some o ∧ (data t).sequences.lookup i = some [x.value] :=
  IteratorBox.constructed ((construct_eq _ _).symm.trans (Flow.Linear.trace_iff.mp ran))

def installGetter : Code Memory Unit :=
  .read fun h => fetch (staticRead h stringProto iteratorKey) fun saved =>
    insist (decide (saved = .object stringFn)) <|
      let t := setLocal (setLocal h "originalStringIterator" false saved) "observedType" true .undef
      .write t <| fetch (t.node stringProto) fun obj =>
        fetch (Objects.Properties.define obj iteratorKey {getter := some (some IteratorBox.textGetter)})
          fun next => .write (t.setNode stringProto next) (.done ())

theorem getter_eq (h : Memory) : store installGetter h = IteratorBox.installGetter h := by
  rw [installGetter,store_read,store_fetch,IteratorBox.installGetter]
  apply continue_eq
  intro saved
  rw [store_test,store_write,store_fetch]
  apply continue_eq
  rintro ⟨⟩
  dsimp only
  apply continue_eq
  intro obj
  rw [store_fetch]
  rfl

end JsProof.JSCert.Registered.IteratorBoxing

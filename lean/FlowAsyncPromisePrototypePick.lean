import FlowAsyncPromisePrototypeDefine
import FlowAsyncPromiseOrderCollect
import FlowLinearIsolate

/-!
Read the result array's inherited then with the array as receiver.
The direct lookup and captured completion precede deletion in all
cases. The synchronous resolver sees the selected view of then.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromisePrototypeComposition
open AsyncPromisePrototype
open PromiseMethod (World Job)
open AsyncPromiseOrder (State Group)
open Flow.Linear (Code effect store machine expansion fetch insist isolate)


def asPick : Objects.Completion Objects.Value → Code Heap Pick
  | .normal (.primitive .undef) => .done .absent
  | .normal (.object i) => insist (i == method) (.done .callable)
  | .throwValue (.object i) => insist (i == sentinel) (.done .throwing)
  | _ => .blocked "unsupported inherited value"

def pick := (read result thenKey).bind asPick

theorem pick_eq (h : Heap) : effect pick h = select h := by
  rw [pick,Flow.Linear.sequence,read_eq,select]
  cases get h result thenKey with
  | none => rfl
  | some a =>
    obtain ⟨out,t⟩ := a
    dsimp only [Option.bind_eq_bind,Option.bind]
    cases out with
    | normal v =>
      cases v with
      | primitive v => cases v <;> rfl
      | object i =>
        rw [asPick]
        dsimp only
        cases (i == method) <;> rfl
      | _ => rfl
    | throwValue v =>
      cases v with
      | object i =>
        rw [asPick]
        dsimp only
        cases (i == sentinel) <;> rfl
      | _ => rfl
    | typeError => rfl

def finish (g : Group) (w : World) (p : Pick) : Code Heap Opened :=
  (isolate (project w p) (PromiseNative.complete g (AsyncPromiseOrder.empty g))).bind fun done =>
    erase.bind fun _ => .read fun h =>
      let clean := dropView w done.2
      .done ⟨h,g,p,clean.bind "promise" (.value (.promise g.cap.dest))⟩

def finishing (g : Group) (w : World) (p : Pick) (t : Heap) : Option Opened := do
  let v ← AsyncPromiseOrder.complete g (project w p) (AsyncPromiseOrder.empty g)
  let h ← removeThen t
  return ⟨h,g,p,(dropView w v).bind "promise" (.value (.promise g.cap.dest))⟩

theorem finish_eq (g : Group) (w : World) (p : Pick) (t : Heap) :
    effect (finish g w p) t = (finishing g w p t).map fun x => (x,x.heap) := by
  rw [finish,Flow.Linear.sequence,Flow.Linear.isolate_eq,Flow.Linear.store_effect,
    PromiseNative.complete_eq,finishing]
  cases AsyncPromiseOrder.complete g (project w p) (AsyncPromiseOrder.empty g) with
  | none => rfl
  | some v =>
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.resume,erase_eq]
    cases removeThen t <;> rfl

def openResult (g : Group) : Code Heap Opened :=
  (isolate saved (AsyncPromiseOrderComposition.reserve g)).bind fun initialState =>
    (array result []).bind fun _ =>
      pick.bind (finish g initialState.2.world)

def inherited (op : Product) (hook : Hook) : Code Heap Opened :=
  (install hook).bind fun _ => (array source []).bind fun _ =>
    openResult (saved.makeGroup op.op 0)

theorem inherited_eq (op : Product) (hook : Hook) :
    effect (inherited op hook) initial =
      (opening op hook).map fun x => (x,x.heap) := by
  rw [inherited,Flow.Linear.resume,install_eq,opening]
  cases hook.install initial with
  | none => rfl
  | some edited =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Flow.Linear.resume,array_eq]
    cases allocate edited source [] with
    | none => rfl
    | some arg =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [openResult,Flow.Linear.sequence,Flow.Linear.isolate_eq,Flow.Linear.store_effect,
        AsyncPromiseOrderComposition.reserve_eq]
      dsimp only [Option.map,Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.resume,array_eq]
      cases allocate arg result [] with
      | none => rfl
      | some a =>
        dsimp only [Option.bind_eq_bind,Option.bind]
        rw [Flow.Linear.sequence,pick_eq]
        cases select a with
        | none => rfl
        | some b =>
          obtain ⟨p,t⟩ := b
          exact finish_eq (saved.makeGroup op.op 0) _ p t

end JsProof.Test262.AsyncPromisePrototypeComposition

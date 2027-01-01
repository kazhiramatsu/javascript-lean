import FlowAsyncIteratorProxyLoop
import Test262AsyncIteratorProxyJobs

/-! A compare listener is always installed. The notification listener
belongs only to the second trial and dispatches after comparison. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorProxyComposition
open AsyncIteratorProxy
open AsyncIteratorCopy (World Ready Handler listen delivered success nextSync withHeap start plan convert)
open AsyncIteratorCopyComposition (Action)
open AsyncIteratorObserve (logId freshLog ArrayContents)
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (source)
open Assign (indexKey)

def dispatch (c : Context) (p : Trial) (src dst : Nat) (action : Handler)
    (out : Async.Outcome) : Action :=
  match action with
  | .next k => require (dst = 0) <| .read fun s => fetch (s.answer src out) fun
    | .item _ true => finish c k
    | .item x false => match x.value with
      | .scalar d => write c k d
      | _ => .blocked "expected scalar"
    | _ => .blocked "adapter failure"
  | .element k => require (dst = 0) <| match out with
    | .fulfilled (.scalar d) => write c k d
    | _ => .blocked "indexed value"
  | .compare => require (src = 0 ∧ dst = 1 ∧ out = delivered) <| .read fun s =>
    insist (!s.extra.compared && p.check s) <|
      .write {s with extra := {s.extra with compared := true}} (settle dst success)
  | .notify => require (src = 1 ∧ out = success ∧ p.reset = false) <| .read fun s =>
    .write {s with extra := {s.extra with calls := s.extra.calls ++ [[]]}} (settle dst success)

theorem handles (c : Context) (p : Trial) :
    FromSyncComposition.Handles (dispatch c p) (handle c p) := by
  intro s src dst action out
  cases action with
  | next =>
    dsimp only [dispatch,handle]
    rw [store_require,store_read]
    apply continue_eq; intro
    apply store_lookup; intro ans
    cases ans with
    | reject => rfl
    | item x b =>
      cases b with
      | true => exact finish_eq _ _ _
      | false =>
        dsimp only
        rw [ite_eq_right Bool.false_ne_true]
        cases x.value with
        | scalar => exact write_eq _ _ _ _
        | _ => rfl
  | element =>
    dsimp only [dispatch,handle]
    rw [store_require]
    apply continue_eq; intro
    cases out with
    | fulfilled v =>
      cases v with
      | scalar => exact write_eq _ _ _ _
      | _ => rfl
    | rejected => rfl
  | compare =>
    dsimp only [dispatch,handle]
    rw [store_require,store_read,store_test,store_write,FromSyncComposition.settle_eq]
  | notify =>
    dsimp only [dispatch,handle]
    rw [store_require,store_read,store_write,FromSyncComposition.settle_eq]

def install (reset : Bool) : Action :=
  (on 0 1 .compare).bind fun _ => if reset then .done () else attach 1 .notify

theorem install_eq (s : World) (reset : Bool) :
    store (install reset) s = register s reset := by
  rw [install,store_then,FromSyncComposition.on_eq,register]
  apply continue_eq; intro t
  cases reset with
  | true => rfl
  | false =>
    change store (attach 1 .notify) t = _
    rw [FromSyncComposition.attach_eq]
    cases t.link 1 .notify with
    | none => rfl
    | some p => cases p; rfl

def launch (c : Context) (p : Trial) : Action :=
  (pull c 0).bind fun _ => install p.reset

theorem launch_iff {c : Context} {p : Trial} {s : World} :
    p.launch = some (c,s) ↔ ∃ r, p.prepare = some (c,r) ∧
      store (launch c p) (start r) = some s := by
  rw [Trial.launch,launch]
  cases h : p.prepare with
  | none =>
    constructor
    · intro impossible; cases impossible
    · rintro ⟨_,bad,_⟩; cases bad
  | some pair =>
    rcases pair with ⟨target,r⟩
    dsimp only [Option.bind_eq_bind,Option.bind]
    constructor
    · intro ok
      obtain ⟨u,started,more⟩ := GeneratorMeta.unpack ok
      obtain ⟨v,ready,done⟩ := GeneratorMeta.unpack more
      cases done
      refine ⟨r,rfl,?_⟩
      rw [store_then,pull_eq,started]
      exact (install_eq _ _).trans ready
    · rintro ⟨r',hit,run⟩
      cases hit
      rw [store_then,pull_eq] at run
      obtain ⟨u,started,more⟩ := GeneratorMeta.unpack run
      rw [install_eq] at more
      rw [started]
      dsimp only [Option.bind]
      rw [more]; rfl

end JsProof.Test262.AsyncIteratorProxyComposition

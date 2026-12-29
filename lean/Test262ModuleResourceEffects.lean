import Test262ModuleResourceBindings

/-!
Check the flags independently of the test's expectations. The module
body reads the original cell, then a method call reads the same cell.
The call can only write after its own primitive Await operations. For a
local resource $DONE runs inside the method. With a provider the client
cannot run until disposal has returned and its result has been awaited.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.ModuleResource
open Objects Objects.Resources

open ModuleTree (World)

inductive Event where
  | body (value : Bool)
  | invoke (target : Invocation) (value : Bool)
  | resume (n : Nat)
  | assign (value : Bool)
  | awaited
  | complete
  | imported (value : Bool)
  | done
  deriving Repr, DecidableEq

def completion : Mode → List Event
  | .sync => [.complete]
  | _ => [.awaited,.complete]

def tail (s : Source) : List Event :=
  match s.hook.site with
  | .self => .done :: completion s.hook.mode
  | .provider => completion s.hook.mode ++ [.imported s.hook.assignment,.done]

def transcript (s : Source) : List Event :=
  .body s.hook.before :: .invoke call s.hook.inside ::
    (s.hook.waits.map Event.resume ++ .assign s.hook.assignment :: tail s)

def valid (s : Source) :=
  links s && decide (s.hook.initial = s.hook.before) &&
    decide (s.hook.initial = s.hook.inside) && decide (s.hook.initial = false) &&
    decide (s.hook.assignment = true) &&
    (decide (s.hook.mode = .direct) || decide (s.hook.waits = []))

structure Disposal (s : Source) (w : World) : Prop where
  before : ModuleTree.read (install s w) (disposed s) = some (flag s.hook.before)
  inside : ModuleTree.read (install s w) (disposed s) = some (flag s.hook.inside)
  once : s.hook.before = false ∧ s.hook.inside = false
  thisArg : ModuleTree.read (install s w) (resource s) = some (.object 0)
  executed : Exits s.hook.mode s.hook.waits .undef
  assigned : ModuleTree.read (mark s w) (disposed s) = some (flag true)
  retained : ModuleTree.read (mark s w) (resource s) = some (.object 0)
  rejects_repeat : ModuleTree.read (mark s w) (disposed s) ≠ some (flag s.hook.inside)

inductive Completes (s : Source) (w : World) : List Event → Prop where
  | own : s.hook.site = .self → Disposal s w →
      Completes s w (.body false :: .invoke call false ::
        (s.hook.waits.map Event.resume ++ .assign true :: .done :: completion s.hook.mode))
  | exported : s.hook.site = .provider → Disposal s w →
      ModuleTree.fetch (db s) (client s) (mark s w) "disposed" = some (flag true) →
      ModuleTree.fetch (db s) (client s) (mark s w) "resource" = some (.object 0) →
      Completes s w (.body false :: .invoke call false ::
        (s.hook.waits.map Event.resume ++ .assign true ::
          (completion s.hook.mode ++ [.imported true,.done])))

structure Verified (s : Source) : Prop where
  linked : Linked s
  disposal : ∀ w, Disposal s w
  complete : ∀ w, Completes s w (transcript s)

theorem verified {s} (ok : valid s = true) : Verified s := by
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨bindings,a⟩,b⟩,initial⟩,write⟩,waits⟩ := ok
  have before := a.symm.trans initial
  have inside := b.symm.trans initial
  have graph := linked bindings
  have calls := exits s.hook.mode s.hook.waits .undef (fun h => ⟨waits.resolve_left h,rfl⟩)
  have step (w : World) : Disposal s w := by
    have start := (installed s w).1
    have stop := (marked s w).1
    rw [write] at stop
    refine ⟨?_,?_,⟨before,inside⟩,(installed s w).2,calls,stop,(marked s w).2,?_⟩
    · rw [← a]; exact start
    · rw [← b]; exact start
    · rw [stop,inside]; decide
  refine ⟨graph,step,?_⟩
  intro w
  unfold transcript tail
  rw [before,inside,write]
  cases site : s.hook.site with
  | self => exact .own site (step w)
  | provider =>
    obtain ⟨read,resource_⟩ := graph.visible site w
    rw [write] at read
    exact .exported site (step w) read resource_

theorem Completes.unique {s w a b} (p : Completes s w a) (q : Completes s w b) : a = b := by
  cases p <;> cases q <;> try rfl
  · have a : s.hook.site = .self := by assumption
    have b : s.hook.site = .provider := by assumption
    cases a.symm.trans b
  · have a : s.hook.site = .self := by assumption
    have b : s.hook.site = .provider := by assumption
    cases a.symm.trans b

structure Counts where
  done : Nat := 0
  complete : Nat := 0
  invoke : Nat := 0
  assign : Nat := 0
  deriving Repr, DecidableEq

def count : List Event → Counts
  | [] => {}
  | .done::es => {count es with done := (count es).done + 1}
  | .complete::es => {count es with complete := (count es).complete + 1}
  | .invoke _ _::es => {count es with invoke := (count es).invoke + 1}
  | .assign _::es => {count es with assign := (count es).assign + 1}
  | .body _::es | .resume _::es | .awaited::es | .imported _::es => count es

theorem skips (ns : List Nat) (xs : List Event) :
    count (ns.map Event.resume ++ xs) = count xs := by
  induction ns with
  | nil => rfl
  | cons n ns ih => exact ih

theorem exactly_once {s w events} (ok : Completes s w events) :
    count events = ⟨1,1,1,1⟩ := by
  cases ok <;> rw [count,count,skips] <;> cases s.hook.mode <;> rfl

end JsProof.Test262.ModuleResource

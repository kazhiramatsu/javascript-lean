import Test262SmArraySubclassMutation

/-!
Use actual Array Iterator steps for every live element and the final exhausted read. Each check compares the observed prototype with the class's prototype by object identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmArraySubclass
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

open SmTargetCall (target same loopHead counter Rounds)
open CallTarget (Frame getNewTarget)

open Proxies
open GeneratorMeta (fn hidden link)
open Assign (lengthKey indexKey)

open SmArrayTarget (image create create_ok)
open Objects.Iteration
open SmSuperDispatch (Invoked)


abbrev layout := SmSuperSpread.layout
def state (h : Store) (i : Nat) : Indexed.World Unit := ⟨h,⟨some 12,.value,i⟩⟩
def liveStep (h : Store) (i : Nat) := Indexed.emit layout (state h (i+1)) (.object (idAt i)) false
def finalStep (h : Store) (i : Nat) := Indexed.finish layout (Indexed.stopped (state h i))

variable {c : String} {label : Option V} {n i : Nat} {o : Object} {h : Store}

theorem plain_read {j k v w e b} (node : h.node j = some o)
    (field : o.own k = some (.data v w e b)) : Indexed.read h j k = some v := by
  have enough : 1 ≤ h.nodes.length := Nat.lt_of_le_of_lt (Nat.zero_le _) (Heap.node_lt node)
  have path := Search.mono (Search.own (n:=0) node field) enough
  exact repack (search_iff.mp path) rfl

theorem Roster.measured (ok : Roster c label h o n) (i : Nat) :
    (Indexed.plain layout).length (state h i) 12 = some (n,state h i) := by
  have sized : Indexed.size h 12 = some n := by
    have hit : Indexed.read h 12 lengthKey = some (num n) := plain_read ok.node ok.dense.length
    rw [Indexed.size,hit]
    exact congrArg some (exact_size ok.bound)
  change (Indexed.size h 12).map _ = _
  rw [sized]
  rfl

theorem Roster.resume (ok : Roster c label h o n) (lt : i < n) :
    Indexed.resume25 layout (state h i) = some (liveStep h i) := by
  apply Indexed.pure_step.mpr
  have hit : Indexed.read h 12 (indexKey i) = some (.object (idAt i)) :=
    plain_read ok.node (ok.dense.item i lt)
  apply Indexed.Step.emit (a:=12) rfl (ok.measured i) (Nat.le_trans ok.bound (by decide)) lt
  apply Indexed.Selected.value
  change (Indexed.read h 12 (indexKey i)).map _ = _
  rw [hit]
  rfl

theorem Roster.exhaust (ok : Roster c label h o n) :
    Indexed.resume25 layout (state h n) = some (finalStep h n) :=
  Indexed.pure_step.mpr (.exhausted rfl (ok.measured n) (Nat.le_trans ok.bound (by decide))
    (Nat.le_refl _))

structure Check (h : Store) (i : Nat) : Prop where
  read : Get deny h 12 (indexKey i) (.object 12) 1 (.normal (.object (idAt i)),h)
  step : Indexed.resume25 layout (state h i) = some (liveStep h i)
  fresh : IteratorResult.Created h 0 (.object (idAt i)) false h.nodes.length (liveStep h i).2.heap
  more : let t := (liveStep h i).2.heap
         Get deny t h.nodes.length IteratorResult.doneKey (.object h.nodes.length) 1
           (.normal (flag false),t)
  value : let t := (liveStep h i).2.heap
          Get deny t h.nodes.length IteratorResult.valueKey (.object h.nodes.length) 1
            (.normal (.object (idAt i)),t)
  checked : let t := (liveStep h i).2.heap
            ∀ r, Lineage.objectGet r t (.object (idAt i)) = some (.normal (.object 10),t) ∧
              Get deny t 11 (key "prototype") (.object 11) 1 (.normal (.object 10),t) ∧
              Properties.same (.object 10) (.object 10) = true

theorem Roster.check (ok : Roster c label h o n) (lt : i < n) :
    Check h i ∧ Roster c label (liveStep h i).2.heap o n := by
  have retained := ok.allocated (IteratorResult.object 0 (.object (idAt i)) false)
  have allocated := IteratorResult.created h 0 (.object (idAt i)) false
  exact ⟨⟨ok.atIndex lt,ok.resume lt,allocated,(allocated.reads deny).2,(allocated.reads deny).1,
    retained.compare lt⟩,retained⟩

end JsProof.Test262.SmArraySubclass

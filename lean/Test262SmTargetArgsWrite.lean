import Test262SmTargetArgsRead

/-!
Create the first absent own index through ordinary [[Set]]. Preserve the length descriptor, actuals and every selected parameter-map entry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetArgs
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

open SmTargetCall (target same loopHead current function step Active Rounds)
open Assign (indexKey lengthKey)
open Arguments (visible atIndex)

open Arguments.Selection (linked)

-- No index is inherited from Object.prototype in this realm.
def image (xs : List V) := Arrays.build (some 0) xs.length (xs.map some)
def before (xs : List V) : Store := ⟨[{},visible 0 xs,image xs],()⟩
def updated (xs : List V) (v : V) := (visible 0 xs).put (indexKey xs.length) (.fresh v)
def after (xs : List V) (v : V) := (before xs).setNode 1 (updated xs v)

theorem firstMissing (xs : List V) : atIndex xs xs.length = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

structure Written (strict : Bool) (params : List String) (xs : List V) (v : V) : Prop where
  first : (visible 0 xs).own (indexKey xs.length) = none
  unmapped : linked strict xs.length params xs.length = false
  put : Objects.Set deny (before xs) 1 (indexKey xs.length) v (.object 1) 2
    (.normal true,after xs v)
  installed : Get deny (after xs v) 1 (indexKey xs.length) (.object 1) 1
    (.normal v,after xs v)
  length : Get deny (after xs v) 1 lengthKey (.object 1) 1
    (.normal (num xs.length),after xs v)
  indices : ∀ i, i < xs.length → ∀ a, atIndex xs i = some a →
    let b : Arguments.Binding := ⟨a,linked strict xs.length params i⟩
    let d := (updated xs v).own (indexKey i)
    Get deny (after xs v) 1 (indexKey i) (.object 1) 1 (.normal a,after xs v) ∧
      b.coherent d ∧ b.sync d = b

theorem write (strict : Bool) (params : List String) {xs : List V}
    (size : xs.length < Arrays.maxLength) (v : V) : Written strict params xs v := by
  have obj : (before xs).node 1 = some (visible 0 xs) := rfl
  have nextObj : (after xs v).node 1 = some (updated xs v) := Heap.node_setNode obj _
  have missing := Arguments.initial_index 0 xs xs.length (Nat.le_of_lt size) size
  rw [firstMissing] at missing
  have notMapped : linked strict xs.length params xs.length = false := by
    unfold linked
    rw [decide_eq_true (Nat.le_refl _),Bool.or_true]
    rfl
  refine ⟨missing,notMapped,⟨none,.parent obj missing (j:=0) rfl
    (.missing (o:={}) rfl rfl rfl),.absent (.create obj missing rfl)⟩,?_,?_,?_⟩
  · exact ⟨_,.own nextObj (Object.own_put ..),.data⟩
  · have len : (updated xs v).own lengthKey = some (Arguments.size xs.length) :=
      (Arguments.index_frame _ _ _ size).trans (Arguments.initial_length ..)
    exact ⟨_,.own nextObj len,.data⟩
  · intro i lt a atI
    have inside := Nat.lt_trans lt size
    have unchanged : (updated xs v).own (indexKey i) = (visible 0 xs).own (indexKey i) :=
      Object.own_put_other _ (fun eq => Nat.ne_of_lt lt (Arrays.indexKey_injective inside size eq)) _
    have was := Arguments.initial_index 0 xs i (Nat.le_of_lt size) inside
    rw [atI] at was
    dsimp only
    rw [unchanged]
    exact ⟨⟨_,.own nextObj (unchanged.trans was),.data⟩,
      Arguments.Selection.initial 0 (Nat.le_of_lt size) inside atI strict params⟩

-- A write to arguments[length] can never affect the function's
-- [[NewTarget]], including a constructor invoked with no actuals.

structure Context where
  frame : CallTarget.Frame
  bag : Store

def run (args : Context) (v : V) : Option Context := do
  let (.normal (.primitive (.number n)),h) ← Objects.get deny args.bag 1 lengthKey (.object 1) 1 | none
  let n ← Arrays.asLength n
  let (.normal true,t) ← Objects.set deny h 1 (indexKey n) v (.object 1) 2 | none
  pure { args with bag := t }

structure Saved (strict : Bool) (params : List String) (frame : CallTarget.Frame) (v : V) : Prop where
  write : Written strict params frame.args v
  execution : run ⟨frame,before frame.args⟩ v = some ⟨frame,after frame.args v⟩
  holds : ∀ outer post, run ⟨frame,before frame.args⟩ v = some post →
    CallTarget.getNewTarget (some frame::outer) = CallTarget.getNewTarget (some post.frame::outer)

theorem save (strict : Bool) (params : List String) (frame : CallTarget.Frame)
    (small : frame.args.length < Arrays.maxLength) (v : V) : Saved strict params frame v := by
  have written := write strict params small v
  have len : Get deny (before frame.args) 1 lengthKey (.object 1) 1
      (.normal (num frame.args.length),before frame.args) :=
    ⟨_,.own (o:=visible 0 frame.args) rfl (Arguments.initial_length ..),.data⟩
  have ok : run ⟨frame,before frame.args⟩ v = some ⟨frame,after frame.args v⟩ := by
    unfold run
    exact repack (get_iff.mp len) (repack (Arrays.asLength_natural (Nat.le_of_lt small))
      (repack (set_iff.mp written.put) rfl))
  refine ⟨written,ok,?_⟩
  intro outer post done
  rw [ok] at done
  cases done
  rfl

end JsProof.Test262.SmTargetArgs

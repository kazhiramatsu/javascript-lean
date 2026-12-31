import Test262SmSuperIterationKeys

/-!
Take the iterator's next method once. Interleave successful next calls and super writes, then read done without a further value read. The receiver is also the home object, so the second write uses its updated state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperIteration
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)

open SmSuperAccess (constant)


open SmSuperDelete (Finds Finished receiver enter Seen stack)

open SmSuperAccess (hooks)
open AsyncActivation (bindThis)

open SmSuperAbsent (Caught caught issue after methodObject)

open SmSuperDispatch (number)
open Objects.Iteration

namespace Items

open SmSuperSpread (layout iterator)
def home := methodObject "testForOf" 13
def method := fn 1 "testForOf" 0
def source (p : Program) := (Arrays.literal (some 4) [some (num p.first),some (num p.second)]).getD {}
def begin (p : Program) := stack (Keys.done p) [home,method]
def allocated (p : Program) := ((begin p).allocate (source p)).2
def before (p : Program) := ((allocated p).allocate iterator).2
def cell (n : Nat) := home.put (key "prop") (.fresh (num n))
def yielded (n : Nat) := IteratorResult.object 0 (num n) false
def middle (p : Program) := stack (Keys.done p)
  [cell p.first,method,source p,iterator,yielded p.first]
def done (p : Program) := stack (Keys.done p)
  [cell p.second,method,source p,iterator,yielded p.first,yielded p.second]

def cursor (h : Store) (i : Nat) : Indexed.World Unit := ⟨h,⟨some 14,.value,i⟩⟩
def emitted (h : Store) (i : Nat) (v : V) := Indexed.emit layout (cursor h (i+1)) v false
def finish (h : Store) := Indexed.finish layout (Indexed.stopped (cursor h 2))

structure Pulled (h : Store) (i n : Nat) (t : Store) : Prop where
  index : Get deny h 14 (Assign.indexKey i) (.object 14) 1 (.normal (num n),h)
  step : Indexed.Step (Indexed.plain layout) (cursor h i) (emitted h i (num n))
  result : IteratorResult.Created h 0 (num n) false h.nodes.length (emitted h i (num n)).2.heap
  read : let u := (emitted h i (num n)).2.heap
    Get deny u h.nodes.length IteratorResult.doneKey (.object h.nodes.length) 1 (.normal (flag false),u) ∧
    Get deny u h.nodes.length IteratorResult.valueKey (.object h.nodes.length) 1 (.normal (num n),u)
  body : Hit (emitted h i (num n)).2.heap 12 12 i (num n) t

theorem pulled {h i n t}
    (item : Get deny h 14 (Assign.indexKey i) (.object 14) 1 (.normal (num n),h))
    (pull : Indexed.resume25 layout (cursor h i) = some (emitted h i (num n)))
    (hit : Hit (emitted h i (num n)).2.heap 12 12 i (num n) t) :
    Pulled h i n t := by
  have created := IteratorResult.created h 0 (num n) false
  exact ⟨item,Indexed.pure_step.mp pull,created,
    ⟨(created.reads deny).2,(created.reads deny).1⟩,hit⟩

theorem measure {h : Store} (len : Indexed.read h 14 Assign.lengthKey = some (num 2)) (i : Nat) :
    (Indexed.plain layout).length (cursor h i) 14 = some (2,cursor h i) := by
  change (Indexed.size h 14).map _ = _
  rw [Indexed.size,len]; rfl

theorem item {h : Store} {i n : Nat} (len : Indexed.read h 14 Assign.lengthKey = some (num 2))
    (lt : i < 2) (read : Indexed.read h 14 (Assign.indexKey i) = some (num n)) :
    Indexed.resume25 layout (cursor h i) = some (emitted h i (num n)) := by
  apply Indexed.pure_step.mpr
  apply Indexed.Step.emit (a:=14) rfl (measure len i) (by decide) lt
  exact Indexed.Selected.value (congrArg (Option.map (fun v => (v,cursor h (i+1)))) read)

theorem first (p : Program) : Pulled (before p) 0 p.first (middle p) := by
  let h := (emitted (before p) 0 (num p.first)).2.heap
  have w := written (home:=12) (recv:=12) (field:="prop") (v:=num p.first) (h:=h)
    (o:=home) rfl rfl rfl rfl (.create (o:=home) rfl rfl rfl)
  exact pulled (get_iff.mpr rfl) (item rfl (by decide) rfl)
    ⟨w,get_iff.mpr rfl,SmClassLoop.advance (by decide) (by decide)⟩

theorem second (p : Program) : Pulled (middle p) 1 p.second (done p) := by
  let h := (emitted (middle p) 1 (num p.second)).2.heap
  have w := written (home:=12) (recv:=12) (field:="prop") (v:=num p.second) (h:=h)
    (o:=cell p.first) rfl rfl rfl rfl
    (.replace (o:=cell p.first) (old:=num p.first) (e:=true) (c:=true) rfl rfl)
  exact pulled (get_iff.mpr rfl) (item rfl (by decide) rfl)
    ⟨w,get_iff.mpr rfl,SmClassLoop.advance (by decide) (by decide)⟩

structure Trace (p : Program) : Prop where
  literal : SmSuperDelete.Named.Literal (Keys.done p) (begin p) 12 "testForOf" 0
  lookup : Finds (begin p) 12 "testForOf" 13 1
  array : SmSuperSpread.Allocated (begin p) [num p.first,num p.second] 14 (allocated p)
  values : Get deny (allocated p) 14 SmSuperSpread.symbol (.object 14) 2 (.normal (.object 5),allocated p)
  next : Finds (before p) 15 "next" 7 2
  firstItem : Pulled (before p) 0 p.first (middle p)
  secondItem : Pulled (middle p) 1 p.second (done p)
  exhausted : Indexed.Step (Indexed.plain layout) (cursor (done p) 2) (finish (done p))
  stopped : (finish (done p)).2.cursor.source = none
  created : IteratorResult.Created (done p) 0 .undef true 18 (finish (done p)).2.heap
  completed : let t := (finish (done p)).2.heap
    Get deny t 18 IteratorResult.doneKey (.object 18) 1 (.normal (flag true),t)
  final : let t := (finish (done p)).2.heap
    Get deny t 12 (key "prop") (.object 12) 1 (.normal (num p.second),t)

theorem ran (p : Program) : Trace p :=
  ⟨SmSuperDelete.Named.creates _ _ _,get_iff.mpr rfl,SmSuperSpread.array_iff.mp rfl,
    get_iff.mpr rfl,get_iff.mpr rfl,first _,second _,.exhausted (a:=14) rfl (measure rfl _) (by decide) (Nat.le_refl 2),rfl,
    IteratorResult.created _ _ _ _,get_iff.mpr rfl,get_iff.mpr rfl⟩
end Items

end JsProof.Test262.SmSuperIteration

import Test262SmSuperHomeLoop

/-!
Interleave iterator resumptions with constructors and writes. Read the last done flag before allocating the independent assertion array.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperHome
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration

namespace Loop
open SmSuperPattern (empty one two)


abbrev FindsIndex (h : Store) (i c : Nat) :=
  Get deny h 30 (Assign.indexKey i) (.object 30) 1 (.normal (.object c),h)

structure Pulled (h : Store) (i c : Nat) : Prop where
  index : FindsIndex h i c
  step : Indexed.Step (Indexed.plain SmSuperSpread.layout) (cursor h i) (emitted h i c)
  created : IteratorResult.Created h 0 (.object c) false h.nodes.length (next h i c)
  done : Get deny (next h i c) h.nodes.length IteratorResult.doneKey (.object h.nodes.length)
    1 (.normal (flag false),next h i c)
  value : Get deny (next h i c) h.nodes.length IteratorResult.valueKey (.object h.nodes.length)
    1 (.normal (.object c),next h i c)

theorem pulled {h i c} (index : FindsIndex h i c)
    (ok : Indexed.resume25 SmSuperSpread.layout (cursor h i) = some (emitted h i c)) : Pulled h i c := by
  have created := IteratorResult.created h 0 (.object c) false
  exact ⟨index,Indexed.pure_step.mp ok,created,(created.reads deny).2,(created.reads deny).1⟩

def exited (p : Program) := (endOf (done p)).2.heap
def want1 (p : Program) := text p.expected1
def want2 (p : Program) := text p.expected2
def result (p : Program) := ((exited p).allocate (literal (want1 p) (want2 p))).2

structure Trace (p : Program) : Prop where
  firstBase : Creates firstClass 23 (TargetSuper.proto (some 0) 24) "test" 0 first
  secondBase : Creates secondClass 26 (TargetSuper.proto (some 0) 27) "test" 0 second
  log : SmSuperSpread.Allocated second [] 29 allocated
  input : SmSuperSpread.Allocated allocated [.object 24,.object 27] 30 parentArray
  method : Get deny parentArray 30 SmSuperSpread.symbol (.object 30) 2
    (.normal (.object 5),parentArray)
  nextMethod : Finds before 31 "next" 7 2
  next1 : Pulled before 0 24
  one : Body p 0 24 34 (x p) empty (next before 0 24) (interim p)
  next2 : Pulled (interim p) 1 27
  two : Body p 1 27 39 (y p) (SmSuperPattern.one (x p))
    (next (interim p) 1 27) (done p)
  last : Indexed.Step (Indexed.plain SmSuperSpread.layout) (cursor (done p) 2) (endOf (done p))
  exhausted : (endOf (done p)).2.cursor.source = none
  created : IteratorResult.Created (done p) 0 .undef true 42 (exited p)
  complete : Get deny (exited p) 42 IteratorResult.doneKey (.object 42) 1
    (.normal (flag true),exited p)
  expected : SmSuperSpread.Allocated (exited p) [want1 p,want2 p] 43 (result p)
  stored : (result p).node 29 = some (SmSuperPattern.two (x p) (y p))
  home1 : (result p).node 33 = some (shape 34 23)
  home2 : (result p).node 38 = some (shape 39 26)

theorem measure {h : Store} (len : Indexed.read h 30 Assign.lengthKey = some (num 2)) (i : Nat) :
    (Indexed.plain SmSuperSpread.layout).length (cursor h i) 30 = some (2,cursor h i) := by
  change (Indexed.size h 30).map _ = _
  rw [Indexed.size,len];rfl

theorem emit {h : Store} {i c : Nat} (len : Indexed.read h 30 Assign.lengthKey = some (num 2))
    (lt : i < 2) (read : Indexed.read h 30 (Assign.indexKey i) = some (.object c)) :
    Indexed.resume25 SmSuperSpread.layout (cursor h i) = some (emitted h i c) := by
  apply Indexed.pure_step.mpr
  apply Indexed.Step.emit (a:=30) rfl (measure len i) (by decide) lt
  exact Indexed.Selected.value (congrArg (Option.map (fun v => (v,cursor h (i+1)))) read)

set_option maxHeartbeats 800000 in
theorem trace (p : Program) : Trace p :=
  ⟨creates rfl rfl rfl rfl,creates rfl rfl rfl rfl,
    SmSuperSpread.array_iff.mp rfl,SmSuperSpread.array_iff.mp rfl,get_iff.mpr rfl,
    get_iff.mpr rfl,pulled (get_iff.mpr rfl) (emit rfl (by decide) rfl),earlier p,pulled (get_iff.mpr rfl) (emit rfl (by decide) rfl),
    later p,.exhausted (a:=30) rfl (measure rfl _) (by decide) (Nat.le_refl 2),rfl,IteratorResult.created _ _ _ _,get_iff.mpr rfl,
    SmSuperSpread.array_iff.mp rfl,rfl,rfl,rfl⟩

end Loop

end JsProof.Test262.SmSuperHome

import Test262SmClassEnvironmentsMethod

/-!
Both constructors enter the dense array as distinct object references. The iterator projection consumes both values and its terminal result. Each loop body only attempts a lexical write and allocates a caught TypeError in the separate harness projection. No body updates an array or iterator slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassEnvironments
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

open Objects.Iteration
open SmSuperSpread (Allocated Spread spread array)

def roster : List V := [.object 9,.object 11]

def bases (l : Loop) : Store :=
  SmSuperSpread.install (SmSuperSpread.install SmSuperSpread.initial l.left.name 0) l.right.name 0

def ForOf (l : Loop) :=
  (bases l).node 9 = some (TargetSuper.constructor l.left.name 0 1 8) ∧
  (bases l).node 11 = some (TargetSuper.constructor l.right.name 0 1 10) ∧
  ∃ h w, Allocated (bases l) roster 12 h ∧ Spread h 12 2 roster w ∧ w.cursor.source = none

def ordered (l : Loop) : Option (List V) := do
  let (_,h) ← array (bases l) roster
  let (vs,_) ← spread h 12 2
  pure vs

theorem ordered_iff {l} : ordered l = some roster ↔ ForOf l := by
  constructor
  · intro route
    obtain ⟨⟨i,h⟩,created,walk⟩ := unpack route
    have slot : i = 12 := by
      have index := congrArg (Option.map Prod.fst) created
      exact (Option.some.inj (show some 12 = some i from index)).symm
    cases slot
    obtain ⟨⟨vs,w⟩,steps,done⟩ := unpack walk
    cases done
    have out := SmSuperSpread.spread_iff.mp steps
    exact ⟨rfl,rfl,h,w,SmSuperSpread.array_iff.mp created,out,out.done⟩
  · rintro ⟨_,_,h,w,created,steps,_⟩
    exact repack (SmSuperSpread.array_iff.mpr created)
      (repack (SmSuperSpread.spread_iff.mpr steps) rfl)

def errors (h : World) := next .typeError (next .typeError h)

structure Throws (l : Loop) (h : World) : Prop where
  names : ForOf l
  first : Denied l.left
  caught : Checked .typeError h (next .typeError h)
  second : Denied l.right
  repeated : Checked .typeError (next .typeError h) (errors h)

def Loop.ok (l : Loop) :=
  decide (ordered l = some roster) &&
    (decide (l.left.keyName = l.left.name) && decide (l.right.keyName = l.right.name))

theorem throws_iff {l h} (ready : Ready h) : Loop.ok l = true ↔ Throws l h := by
  rw [Loop.ok,Bool.and_eq_true_iff,decide_eq_true_iff,ordered_iff,Bool.and_eq_true_iff,denied_iff,denied_iff]
  exact ⟨fun yes => ⟨yes.1,yes.2.1,ready.checked _,yes.2.2,(ready.after _).checked _⟩,
    fun trace => ⟨trace.names,trace.first,trace.second⟩⟩

theorem advanced {h} (ready : Ready h) : Ready (errors h) :=
  (ready.after _).after _

end JsProof.Test262.SmClassEnvironments

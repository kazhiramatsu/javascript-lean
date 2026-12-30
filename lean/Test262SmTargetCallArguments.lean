import Test262SmTargetCallRealm

/-!
Wrapper installation leaves the original prototype accessible. A spread follows the dense array iterator to exhaustion and preserves the complete vector. Only the first formal determines SameValue, independent of every other actual argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetCall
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

theorem Built.active {x m h} (made : Built x m h) : Active h := by
  cases m with
  | direct code => rw [made.2];exact ⟨_,rfl,rfl⟩
  | bound =>
    obtain ⟨_,o,v,a,b,w,c,found,len,put,got,named⟩ := BoundMetadata.normal made.2
    have unchanged := SmSuperDispatch.unchanged got
    have origin : a = ((bindRealm x).allocate (BoundMetadata.shell o)).2 := by
      change BoundMetadata.LengthRead _ _ o _ _ at len
      unfold BoundMetadata.LengthRead at len
      split at len
      · cases len;rfl
      · exact SmSuperDispatch.unchanged len
    obtain ⟨_,_,_,_,noName⟩ := BoundMetadata.installed named
    obtain ⟨_,_,_,_,noLength⟩ := BoundMetadata.installed put
    refine ⟨value x 1,?_,rfl⟩
    rw [noName _ (by decide),unchanged,noLength _ (by decide),origin]
    exact Heap.allocate_preserves (show (bindRealm x).node function = some (value x 1) from rfl) _

def Arg.val : Arg → V
  | .target => .object function
  | .wrapper => .object SmTargetCall.wrapper
  | .undef => .undef
  | .null => .primitive .null
  | .nat n => num n

def Row.args (r : Row) := r.inputs.map Arg.val

-- Array cells contain the same object references as the argument
-- expressions. The array is private and its only consumer is spread.
-- The argument projection uses the same reserved target slots.
def argumentRealm := (((bindRealm "").allocate {prototype := some 1}).2)

def vector (values : List V) : Option (List V) := do
  let (i,h) ← SmSuperSpread.array argumentRealm values
  let (supplied,_) ← SmSuperSpread.spread h i values.length
  pure supplied

def Expanded (values : List V) :=
  ∃ i h w, SmSuperSpread.Allocated argumentRealm values i h ∧
    SmSuperSpread.Spread h i values.length values w ∧ w.cursor.source = none

theorem vector_iff {xs} : vector xs = some xs ↔ Expanded xs := by
  constructor
  · intro ok
    obtain ⟨⟨i,h⟩,alloc,ok⟩ := unpack ok
    obtain ⟨⟨ys,w⟩,spread,last⟩ := unpack ok
    cases last
    have route := SmSuperSpread.spread_iff.mp spread
    exact ⟨i,h,w,SmSuperSpread.array_iff.mp alloc,route,route.done⟩
  · rintro ⟨i,h,w,alloc,spread,_⟩
    exact repack (SmSuperSpread.array_iff.mpr alloc)
      (repack (SmSuperSpread.spread_iff.mpr spread) rfl)

def supplied (r : Row) :=
  if r.expanded then decide (vector r.args = some r.args) else true

theorem supplied_iff {r} : supplied r = true ↔ (r.expanded = true → Expanded r.args) := by
  unfold supplied
  split
  · next yes =>
    rw [decide_eq_true_iff,vector_iff]
    exact ⟨fun ok _ => ok,fun ok => ok yes⟩
  · next no => exact ⟨fun _ eq => False.elim (no eq),fun _ => rfl⟩

def expected (constructor : Bool) : V := if constructor then .object function else .undef

def checks (r : Row) := decide (r.args.head? = some (expected r.construct))

def Compares (frame : CallTarget.Frame) :=
  ∃ first, frame.args.head? = some first ∧ ∀ outer : List (Option CallTarget.Frame),
    CallTarget.getNewTarget (some frame::outer) = some first

theorem compares {r : Row} {frame : CallTarget.Frame} (args : frame.args = r.args)
    (nt : frame.value = expected r.construct) : checks r = true ↔ Compares frame := by
  rw [checks,decide_eq_true_iff]
  constructor
  · intro yes
    exact ⟨_,args ▸ yes,fun _ => congrArg some nt⟩
  · rintro ⟨v,first,hit⟩
    rw [← args,first,← nt]
    exact (hit []).symm

end JsProof.Test262.SmTargetCall

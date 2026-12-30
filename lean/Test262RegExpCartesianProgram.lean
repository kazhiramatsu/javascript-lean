import Test262RegExpCartesianLoops
import Test262RegExpCursorStoreEnvironment
import Test262RegExpSubstitution
import Test262RegExpFactoryStep

/-! The answer table is a Script variable read *after* each
replacement, independent of the strings passed into the operation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 27000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpCartesian
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpExecFallback (Atom empty fill Filled filled)
open RegExpCursorStore (number)
open Iteration
open RegExpCursorStore (declare Declared declared)

structure Program where
  table : String
  expected : List Text
  counter : String
  matched : Axis
  captured : Axis
  input : Axis
  replacement : Axis
  receiver : String
  deriving Lean.ToExpr

def Program.axes (p : Program) := [p.matched,p.captured,p.input,p.replacement]
def Program.names (p : Program) := [p.table,p.counter,p.matched.name,p.captured.name,
  p.input.name,p.replacement.name,p.receiver]

def initial := RegExpSymbolCall.install RegExpLiveCursor.initial .replace

theorem loaned : Resolved initial RegExpProtocol.Kind.replace.loan := resolved rfl

def prepare (p : Program) : Option (ObjectId × World) := do
  let h ← declare initial p.names
  let (i,t) := h.allocate empty
  let (_,u) ← fill i (atoms p.expected) 0 t
  let z ← place u p.table (.object i)
  return (i,← place z p.counter (number 0))

def Prepared (p : Program) (i : ObjectId) (out : World) :=
  ∃ h t u z vs, (∀ strict, Declared strict initial p.names h) ∧ h.node i = none ∧
    h.allocate empty = (i,t) ∧ Filled i (atoms p.expected) 0 t vs u ∧
    Placed u p.table (.object i) z ∧ Placed z p.counter (number 0) out

theorem prepared (ok : prepare p = some (i,out)) : Prepared p i out := by
  obtain ⟨h,names,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨_,u⟩,made,more⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨z,table,tail⟩ := Assign.bind_some_iff.mp more
  obtain ⟨t,count,done⟩ := Assign.bind_some_iff.mp tail
  cases done
  exact ⟨h,_,u,z,_,declared names,h.allocate_fresh empty,rfl,filled made,placed table,placed count⟩

def loadText (h : World) (name : String) : Option Text := do
  let (.primitive (.text s),_) ← StringMutation.read h globalId (key name) | none
  return s

theorem loaded (ok : loadText h n = some s) : (binding n (text s)).Read h := by
  obtain ⟨_,found,more⟩ := Assign.bind_some_iff.mp ok
  split at more
  next _ _ eq =>
    cases eq
    cases more
    rw [RegExpExecReuse.preserved found] at found
    exact StringMutation.read_iff.mp found
  next => cases more

def path (p : Program) (i n : Nat) (s : Text) : List Lookup :=
  [binding p.table (.object i),binding p.counter (number n),
    ⟨i,Assign.indexKey n,text s⟩]

def observe (p : Program) (i n : Nat) (s : Text) (h : World) : Option World :=
  if decide (n+1 ≤ 2^53) && resolve h (path p i n s) &&
      (binding p.counter (number n)).check h then
    GlobalVar.write globalId h (key p.counter) (number n) (number (n+1))
  else none

structure Observed (p : Program) (i n : Nat) (s : Text) (h t : World) : Prop where
  equal : Resolved h (path p i n s)
  old : (binding p.counter (number n)).Read h
  exactAdd : RegExpFactory.Incremented n
  changed : ∀ strict, GlobalVar.Assigned globalId StringScripts.getter strict h (key p.counter)
    (number n) (number (n+1)) t

theorem observed (ok : observe p i n s h = some t) : Observed p i n s h t := by
  unfold observe at ok
  split at ok
  next yes =>
    obtain ⟨prev,read⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨small,table⟩ := Bool.and_eq_true_iff.mp prev
    exact ⟨resolved table,Lookup.read read,RegExpFactory.incremented (of_decide_eq_true small),
      GlobalVar.assigned StringScripts.getter ok⟩
  next => cases ok

end JsProof.Test262.RegExpCartesian

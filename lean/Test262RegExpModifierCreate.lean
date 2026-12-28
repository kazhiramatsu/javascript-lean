import ObjectRegExpAllocation
import Test262RegExpModifierPattern

/-! The script may create a receiver with a literal or with
new RegExp taking a primitive pattern and optional primitive flags.
Both forms pass through the same allocation, conversion, pattern
compilation, internal slot insertion and positive-zero Set. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpModifier
open Objects
open RegExpContext (Literal)
open RegExpFault (Input)
open RegExpMatch (Lookup)
open StringFlags (Realm create fresh original)
open StringScripts (World State getter)
open RegExpConstructor (Converted raw zero)
open StringMatchIterator (ctor)

structure Source where
  x : Input
  construct : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

def ctorName : Lookup := RegExpInvalid.regexpName
def proto : Lookup := ⟨ctor,RegExpConstructor.protoKey,.object StringFlags.prototype⟩

def canEnter (h : World) (s : Source) :=
  ((!s.construct || ctorName.check h) && proto.check h) &&
    (Strings.allowed s.x.pattern && Strings.allowed s.x.code)

def createRx (r : Realm) (s : Source) : Option (Literal × ObjectId × Realm) :=
  if canEnter r.heap s then do
    let p ← compile s.x
    return (p,create r s.x.code)
  else none

structure Entered (r : Realm) (s : Source) (p : Literal) (i : ObjectId) (u : Realm) : Prop where
  constructorRead : s.construct = true → ctorName.Read r.heap ∧
    StringFlags.isRegExp r.scope r.heap s.x.value = some (.normal false,r.heap)
  prototype : proto.Read r.heap
  fresh : r.heap.node i = none
  initialized : ∃ h,
    r.heap.allocate (raw StringFlags.prototype) = (i,h) ∧
    h.node i = some (raw StringFlags.prototype) ∧
    Converted (RegExpMatch.nativeOps r.scope 0 none) h s.x.value (.normal s.x.pattern,h) ∧
    Converted (RegExpMatch.nativeOps r.scope 0 none) h s.x.options (.normal s.x.code,h) ∧
    Decoded s.x p ∧
    Objects.Set getter h i RegExpExec.lastKey zero (.object i) 3 (.normal true,u.heap)
  receiver : u.heap.node i = some StringFlags.literal
  flags : original u.scope i = some p.flags
  frame : ∀ j o, r.heap.node j = some o → u.heap.node j = some o

theorem entered (ok : createRx r s = some (p,i,u)) : Entered r s p i u := by
  unfold createRx at ok
  split at ok
  next good =>
    obtain ⟨path,size⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨global,base⟩ := Bool.and_eq_true_iff.mp path
    obtain ⟨pattern,flags⟩ := Bool.and_eq_true_iff.mp size
    obtain ⟨q,compiled,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    have spec := decoded compiled
    let t := (r.heap.allocate (raw StringFlags.prototype)).2
    have alloc := fresh r s.x.code
    refine ⟨?_,Lookup.read base,alloc.1,
      ⟨t,rfl,r.heap.node_allocate _,?_,?_,spec,RegExpConstructor.set_zero r.heap _ getter 2⟩,
      alloc.2.1,?_,?_⟩
    · intro invoked
      rw [invoked] at global
      exact ⟨Lookup.read global,rfl⟩
    · exact RegExpConstructor.convert_iff.mp (Strings.MatchCreation.primitive pattern _ t)
    · generalize s.x = x at flags ⊢
      obtain ⟨_,f⟩ := x
      cases f with
      | none => exact RegExpConstructor.convert_iff.mp rfl
      | some => exact RegExpConstructor.convert_iff.mp (Strings.MatchCreation.primitive flags _ t)
    · rw [spec.flags]
      exact alloc.2.2.1
    · intro j o old
      exact Heap.allocate_preserves old _
  next => cases ok

end JsProof.Test262.RegExpModifier

import Test262RegExpModifier
import ObjectRegExpAllocation

/-! A shared Script site for fresh RegExp literals. A language
provides a compiler and a machine with its own execution theorem.
The expected test result is absent from the creation inputs. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSetSite
open Objects
open Values (Text)
open RegExpModifier (Source canEnter proto)
open RegExpMatch (Lookup)
open StringFlags (Realm create fresh original)
open StringScripts (World State getter)
open RegExpConstructor (Converted raw zero)
open RegExpCore (AnswerId)

structure Language (α : Type) where
  compile : Text → Text → Option α
  accepts : α → Text → Bool
  run : α → World → ObjectId → Text → Option (Outcome State AnswerId)
  Executed : α → World → ObjectId → Text → Outcome State AnswerId → Prop
  checked : ∀ {p h i s out}, run p h i s = some out ↔ Executed p h i s out

structure Literal where
  pattern : Text
  flags : Text
  deriving Lean.ToExpr

def Literal.source (x : Literal) : Source := ⟨⟨x.pattern,some x.flags⟩,false⟩

variable {α : Type}

def createRx (m : Language α) (r : Realm) (x : Literal) : Option (α × ObjectId × Realm) :=
  if canEnter r.heap x.source then do
    let p ← m.compile x.pattern x.flags
    return (p,create r x.flags)
  else none

structure Entered (m : Language α) (r : Realm) (x : Literal) (p : α)
    (i : ObjectId) (u : Realm) : Prop where
  prototype : proto.Read r.heap
  fresh : r.heap.node i = none
  initialized : ∃ h,
    r.heap.allocate (raw StringFlags.prototype) = (i,h) ∧
    h.node i = some (raw StringFlags.prototype) ∧
    Converted (RegExpMatch.nativeOps r.scope 0 none) h (.primitive (.text x.pattern))
      (.normal x.pattern,h) ∧
    Converted (RegExpMatch.nativeOps r.scope 0 none) h (.primitive (.text x.flags))
      (.normal x.flags,h) ∧
    m.compile x.pattern x.flags = some p ∧
    Objects.Set getter h i RegExpExec.lastKey zero (.object i) 3 (.normal true,u.heap)
  receiver : u.heap.node i = some StringFlags.literal
  flags : original u.scope i = some x.flags
  frame : ∀ j o, r.heap.node j = some o → u.heap.node j = some o

theorem entered {m : Language α} (ok : createRx m r x = some (p,i,u)) :
    Entered m r x p i u := by
  unfold createRx at ok
  split at ok
  next good =>
    obtain ⟨path,size⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨_,base⟩ := Bool.and_eq_true_iff.mp path
    obtain ⟨pattern,flags⟩ := Bool.and_eq_true_iff.mp size
    obtain ⟨q,compiled,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    let t := (r.heap.allocate (raw StringFlags.prototype)).2
    have alloc := fresh r x.flags
    exact ⟨Lookup.read base,alloc.1,⟨t,rfl,r.heap.node_allocate _,
      RegExpConstructor.convert_iff.mp (Strings.MatchCreation.primitive pattern _ t),
      RegExpConstructor.convert_iff.mp (Strings.MatchCreation.primitive flags _ t),
      compiled,RegExpConstructor.set_zero r.heap _ getter 2⟩,
      alloc.2.1,alloc.2.2.1,fun _ _ old => Heap.allocate_preserves old _⟩
  next => cases ok

end JsProof.Test262.RegExpSetSite

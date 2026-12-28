import Test262RegExpWidePlus
import Test262RegExpSetObserve

/-! Evaluate the RegExp constructor reference before expanding
the arguments. Omitted flags are converted from undefined. The
freshly allocated receiver gets its original flags and lastIndex. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpWide
open Objects
open Values (Text)
open Objects.RegExpWide (Rule)
open RegExpSteps (ops)
open RegExpModifier (ctorName proto)
open RegExpMatch (Lookup)
open RegExpFault (Input)
open StringFlags (Realm create fresh original)
open StringScripts (getter)
open RegExpConstructor (Converted raw zero)

def language : RegExpSetSite.Language Rule where
  compile := compile
  accepts p := RegExpUnicode.allowed p.program.code
  run := Objects.RegExpWide.run ops
  Executed p := RegExpNames.Executed ops p.program
  checked := Objects.RegExpWide.run_iff

structure Args where
  base : Text
  terms : List Part
  flags : Option Text
  deriving Lean.ToExpr

def Args.input (a : Args) : Input := ⟨expand a.base a.terms,a.flags⟩

def canEnter (r : Realm) (a : Args) :=
  ((ctorName.check r.heap && ready r.heap a.base a.terms) && proto.check r.heap) &&
    (Strings.allowed a.input.pattern && Strings.allowed a.input.code)

def construct (r : Realm) (a : Args) : Option (Rule × ObjectId × Realm) :=
  if canEnter r a then do
    let p ← compile a.input.pattern a.input.code
    return (p,create r a.input.code)
  else none

structure Constructed (r : Realm) (a : Args) (p : Rule) (i : ObjectId) (u : Realm) : Prop where
  global : ctorName.Read r.heap
  argument : Expanded r.heap a.base a.terms a.input.pattern
  primitive : StringFlags.isRegExp r.scope r.heap a.input.value = some (.normal false,r.heap)
  prototype : proto.Read r.heap
  fresh : r.heap.node i = none
  initialized : ∃ h,
    r.heap.allocate (raw StringFlags.prototype) = (i,h) ∧
    h.node i = some (raw StringFlags.prototype) ∧
    Converted (RegExpMatch.nativeOps r.scope 0 none) h a.input.value (.normal a.input.pattern,h) ∧
    Converted (RegExpMatch.nativeOps r.scope 0 none) h a.input.options (.normal a.input.code,h) ∧
    Decoded a.input.pattern a.input.code p ∧
    Objects.Set getter h i RegExpExec.lastKey zero (.object i) 3 (.normal true,u.heap)
  receiver : u.heap.node i = some StringFlags.literal
  flags : original u.scope i = some a.input.code
  frame : ∀ j o, r.heap.node j = some o → u.heap.node j = some o

theorem constructed (ok : construct r a = some (p,i,u)) : Constructed r a p i u := by
  unfold construct at ok
  split at ok
  next checked =>
    obtain ⟨path,size⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨args,base⟩ := Bool.and_eq_true_iff.mp path
    obtain ⟨lookup,reads⟩ := Bool.and_eq_true_iff.mp args
    obtain ⟨pattern,flags⟩ := Bool.and_eq_true_iff.mp size
    obtain ⟨q,compiled,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    let t := (r.heap.allocate (raw StringFlags.prototype)).2
    have alloc := fresh r a.input.code
    refine ⟨Lookup.read lookup,expanded reads,rfl,Lookup.read base,alloc.1,
      ⟨t,rfl,r.heap.node_allocate _,?_,?_,decoded compiled,
        RegExpConstructor.set_zero r.heap _ getter 2⟩,
      alloc.2.1,alloc.2.2.1,fun _ _ old => Heap.allocate_preserves old _⟩
    · exact RegExpConstructor.convert_iff.mp (Strings.MatchCreation.primitive pattern _ t)
    · generalize a.input = x at flags ⊢
      obtain ⟨_,f⟩ := x
      cases f with
      | none => exact RegExpConstructor.convert_iff.mp rfl
      | some => exact RegExpConstructor.convert_iff.mp (Strings.MatchCreation.primitive flags _ t)
  next => cases ok

end JsProof.Test262.RegExpWide

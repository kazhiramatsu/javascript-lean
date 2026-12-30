import Test262RegExpPointReferenceBody

/-! The capture layout and all references come from the consumed
pattern. Each capture is assigned a distinct, consecutive index.
The match machine consumes decoded points and restores UTF-16. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
namespace JsProof.Test262.RegExpPointReference
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpCore (Pattern AnswerId)
open Objects.RegExpContext (Term)
open Objects.RegExpLink (Piece Linked link link_iff)
open RegExpSetSite (Literal Language Entered createRx entered)
open RegExpClassCapture (invoke Invoked invoked)
open RegExpGroupView (checkArray ComparedTo compared)
open RegExpSteps (ops)

abbrev Rule := RegExpNamedContext.Program

def compile (s f : Text) : Option Rule := do
  guard (decide (f = [117]))
  guard (RegExpUnicode.checked s && decide (0 < s.length ∧ s.length ≤ 256))
  let (ps,n) ← sequence 0 (s.length+1) s
  let layout := List.replicate n (none : Option Text)
  let p ← link layout ps
  guard (decide (n ≤ 64 ∧ p.slots = List.range' 1 n))
  return ⟨p,layout,true⟩

structure Compiled (s f : Text) (p : Rule) : Prop where
  mode : f = [117] ∧ p.unicode = true
  valid : Text.Valid s ∧ 0 < s.length ∧ s.length ≤ 256
  linked : ∃ ps n, Seq 0 s ps n ∧ p.names = List.replicate n none ∧
    Linked p.names ps p.body ∧ n ≤ 64 ∧ p.body.slots = List.range' 1 n

theorem compiled (ok : compile s f = some p) : Compiled s f p := by
  obtain ⟨_,mode,path⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,valid,next⟩ := Assign.bind_some_iff.mp path
  obtain ⟨⟨ps,n⟩,parsed,rest⟩ := Assign.bind_some_iff.mp next
  obtain ⟨body,linked,tail⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,good,last⟩ := Assign.bind_some_iff.mp tail
  cases last
  obtain ⟨well,lim⟩ := Bool.and_eq_true_iff.mp (RegExpRangeInvalid.guarded valid)
  exact ⟨⟨of_decide_eq_true (RegExpRangeInvalid.guarded mode),rfl⟩,⟨RegExpUnicode.valid well,of_decide_eq_true lim⟩,
    ps,n,sequenced parsed,rfl,link_iff.mp linked,of_decide_eq_true (RegExpRangeInvalid.guarded good)⟩

def language : Language Rule :=
  ⟨compile,RegExpNamedContext.supported,RegExpNamedContext.run ops,
    RegExpNamedContext.Executed ops,RegExpNamedContext.run_iff⟩

theorem restored (p : Rule) (ok : p.unicode = true) (s : Text) :
    p.find s = (Objects.RegExpContext.walk
      (Objects.RegExpContext.compile (RegExpUnicode.points (Strings.Iteration.split s)) {} p.body)
      false 0 (RegExpUnicode.points (Strings.Iteration.split s))).map
       (RegExpUnicode.result .ecma2025 s (Strings.Iteration.split s) 0) := by
  rw [RegExpNamedContext.Program.find,ok];rfl

end JsProof.Test262.RegExpPointReference

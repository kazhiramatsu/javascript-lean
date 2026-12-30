import Test262RegExpSplitOvershootBuild
import ObjectRegExpSplitExtreme

/-! Use only the proved edge case. The budget of two accounts for
one successful probe and the final suffix. Other traces are outside
this entry point. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitOvershoot
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpTemplate (text)
open RegExpTextSeparator (Source make Created created)
open RegExpContext (Literal)
open RegExpMatchAll (Matcher)
open RegExpLiveCursor (cast_text)
open RegExpActions (Prototype prototype prototype_read)
open RegExpProtocol (Kind)
open RegExpReplaceCompile (fnObject)
open RegExpLiveCursor (place Placed placed safe simple)
open StringScripts (matchKey)
open RegExpSplitRealm (initial loan)
open StringMatchIterator (species ctor)
open RegExpExec (execKey)
open RegExpExecArguments (read Saw saw)
open RegExpSplitDeleted (missing invalid)
open RegExpSplit (request Edge)
open RegExpMatches (allocate)

def collect (x : Chain) (n : Nat) (s : Text) (m : Matcher) (v : World) :
    Option (ObjectId × World) := do
  let (j,y) := allocate (ops x n).prototype v
  let q := request (ops x n) s missing m j Arrays.maxLength
  let t ← RegExpSplit.edge (exec n m.id) q y
  if (t.node j).isSome then return (j,t) else none

structure Collected (x : Chain) (n : Nat) (s : Text) (m : Matcher)
    (v : World) (j : ObjectId) (t : World) : Prop where
  events : ∃ y, allocate (ops x n).prototype v = (j,y) ∧
    Edge (exec n m.id) (request (ops x n) s missing m j Arrays.maxLength) y t
  complete : RegExpSplit.Collected (ops x n) s missing .undef m v (.normal (.object j),t)
  present : ∃ obj, t.node j = some obj

theorem collected (ok : collect x n s m v = some (j,t)) : Collected x n s m v j t := by
  unfold collect at ok
  obtain ⟨u,step,ok⟩ := Assign.bind_some_iff.mp ok
  split at ok
  next yes =>
    cases ok
    have edge := RegExpSplit.unrolled step
    refine ⟨⟨_,rfl,edge⟩,⟨_,_,rfl,v.allocate_fresh (Arrays.build (some 1) 0 []),
      (RegExpMatches.fresh 1 v).1,edge.starts 0⟩,?_⟩
    cases hit : t.node v.nodes.length with
    | none => rw [hit] at yes; cases yes
    | some => exact ⟨_,rfl⟩
  next => cases ok

theorem split (first : Started a h x m v) (last : Collected x n s m v j t)
    (valid : Strings.allowed s = true) :
    RegExpSplit.Applied (ops x n) h (.object a.id) (text s) .undef (.normal (.object j),t) ∧
    RegExpArrayResult.Classified 1 j t := by
  obtain ⟨u,picked,absent,_,madeEq⟩ := first
  have readFlags : RegExpFlags.Accessed (getter x) StringFlags.accessor 3 u a.id
      Strings.Protocol.flags (.normal .undef,u) := ⟨none,absent,Objects.read_iff.mpr rfl⟩
  have step : RegExpSplit.Applied (ops x n) h (.object a.id) (text s) .undef
      (.normal (.object j),t) :=
    .normal (cast_text (Strings.allowed_iff.mp valid)) (.normal picked.selected
      (.normal readFlags (.normal (Strings.coerce_iff.mp
        (show Strings.toText (ops x n).realm.strings u .undef =
          some (.normal missing,u) from rfl)) (.normal madeEq last.complete))))
  obtain ⟨_,existsNode⟩ := last.present
  exact ⟨step,RegExpSplit.classified step existsNode⟩

end JsProof.Test262.RegExpSplitOvershoot

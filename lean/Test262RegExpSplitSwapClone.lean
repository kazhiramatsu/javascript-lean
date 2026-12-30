import Test262RegExpSplitSwapMethods

/-! The output array already exists at limit conversion. Inherited
exec on the clone is resolved again on every split attempt. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitSwap
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (Machine Parsed runtime)
open RegExpTemplate (text)
open StringMatchIterator (builtinExec)
open RegExpRecompile (method optional allocate allocated Allocated original scope)
open RegExpCallback (Action install)
open RegExpReplace (parameters functional Rendered Extracted Scanned unboxed)
open RegExpSubstitution (budget Applied applyCall applied_iff)
open RegExpLiveCursor (place Placed placed save Saved saved)
open RegExpProtocol (Kind)
open RegExpClosures (localVar write read_back)
open RegExpReplaceCompile (Receiver fnObject)
open RegExpActions (Prototype prototype prototype_read)
open RegExpExec (execKey)
open RegExpFlags (Flag)
open RegExpMatchReject (put written)
open RegExpTextSeparator (Source initial make Created created)
open RegExpContext (Literal)
open RegExpMatchAll (Matcher)
open RegExpLiveCursor (cast_text)
open RegExpExecArguments (read saw Saw)
open RegExpSplit (sticky)
open RegExpFlags (access Accessed access_iff)

def prepare (x : Site) (s : Text) (h : World) : Option (ObjectId × World) := do
  let r := (ops x).realm
  let (.normal ctor,t) ← SpeciesConstructor.run r.species h x.receiver | none
  let (.normal (.primitive (.text fs)),u) ← access r.species.getter r.flagsGetter
    r.species.fuel t x.receiver Strings.Protocol.flags | none
  let (.normal m,v) ← r.construct u ctor x.receiver (sticky fs) | none
  if Strings.allowed s && Strings.allowed fs && decide (m.id ≠ x.receiver) then
    let (i,w) := RegExpMatches.allocate (ops x).prototype v
    return (i,← perform x m s fs i w)
  else none

def Ordered (x : Site) (s : Text) (h : World) (i : ObjectId) (t : World) :=
  let r := (ops x).realm
  ∃ ctor u fs v m y z,
    SpeciesConstructor.Selected r.species h x.receiver (.normal ctor,u) ∧
    Accessed r.species.getter r.flagsGetter r.species.fuel u x.receiver
      Strings.Protocol.flags (.normal (text fs),v) ∧
    ctor = StringMatchIterator.ctor ∧
    RegExpConstructor.Built (RegExpTextSeparator.intrinsic x.scope x.receiver x.source)
      v x.receiver (sticky fs) (.normal m,y) ∧
    m.id ≠ x.receiver ∧ RegExpMatches.allocate (ops x).prototype y = (i,z) ∧ y.node i = none ∧
    z.node i = some (Arrays.build (some (ops x).prototype) 0 []) ∧
    Performed x m s fs i z t

theorem prepared (ok : prepare x s h = some (i,t)) :
    Ordered x s h i t ∧ RegExpSplit.Applied (ops x) h (.object x.receiver) (text s)
      (.object x.lim.owner) (.normal (.object i),t) := by
  unfold prepare at ok
  obtain ⟨_,getCtor,tail⟩ := Assign.bind_some_iff.mp ok
  split at tail
  rotate_left
  · cases tail
  obtain ⟨_,getFlags,tail⟩ := Assign.bind_some_iff.mp tail
  split at tail
  rotate_left
  · cases tail
  obtain ⟨_,build,tail⟩ := Assign.bind_some_iff.mp tail
  split at tail
  rotate_left
  · cases tail
  split at tail
  next good =>
    obtain ⟨_,ran,done⟩ := Assign.bind_some_iff.mp tail
    cases done
    obtain ⟨both,apart⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨subject,code⟩ := Bool.and_eq_true_iff.mp both
    have kind := SpeciesConstructor.run_iff.mp getCtor
    have flags := access_iff.mp getFlags
    have result := performed ran
    have identity := RegExpTextSeparator.built.mp build
    constructor
    · exact ⟨_,_,_,_,_,_,_,kind,flags,identity.1,identity.2,of_decide_eq_true apart,
        rfl,Heap.allocate_fresh _ (Arrays.build (some (ops x).prototype) 0 []),
        (RegExpMatches.fresh _ _).1,result⟩
    · exact .normal (cast_text (Strings.allowed_iff.mp subject)) (.normal kind (.normal flags
        (.normal (cast_text (Strings.allowed_iff.mp code)) (.normal build
        ⟨_,_,rfl,Heap.allocate_fresh _ (Arrays.build (some (ops x).prototype) 0 []),
          (RegExpMatches.fresh _ _).1,result.restricted⟩))))
  next => cases tail

end JsProof.Test262.RegExpSplitSwap

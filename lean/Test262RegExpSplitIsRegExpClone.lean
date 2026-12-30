import Test262RegExpSplitIsRegExpGetter

/-! The getter's write is threaded into RegExpAlloc. Selection of
[[OriginalSource]] is justified only after running IsRegExp. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitIsRegExp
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
open RegExpFlagSwap (descriptor hooks)
open RegExpLiveCursor (place Placed placed safe simple)
open StringScripts (matchKey)
open StringMatchIterator (ctor)

def intrinsic (x : Site) : RegExpConstructor.Ops State :=
  {RegExpTextSeparator.intrinsic x.scope x.id x.program.source with
    strings.isRegExp := isRx x}

def build (x : Site) : RegExpMatch.Construct := fun h c i f => do
  if c = ctor ∧ i = x.id then
    let t ← query x h
    RegExpConstructor.construct (intrinsic x) f (text x.program.source.pattern) t
  else none

def ops (x : Site) : RegExpSplit.Ops State :=
  {RegExpTextSeparator.ops x.scope x.program.source x.literal with realm.construct := build x}

def Cloned (x : Site) (h : World) (f : Text) (m : Matcher) (t : World) :=
  RegExpConstructor.Built (intrinsic x) h x.id f (.normal m,t) ∧
  ∃ w, Visited x h w ∧
    RegExpConstructor.Selected (intrinsic x) x.id true w
      (.normal (text x.program.source.pattern),w) ∧
    RegExpConstructor.Constructed (intrinsic x) f (text x.program.source.pattern) w (.normal m,t)

theorem cloned (ok : build x h c i f = some (.normal m,t)) :
    c = ctor ∧ i = x.id ∧ Cloned x h f m t := by
  unfold build at ok
  split at ok
  next start =>
    obtain ⟨w,read,call⟩ := Assign.bind_some_iff.mp ok
    have visit := visited read
    have chosen : RegExpConstructor.Selected (intrinsic x) x.id true w
        (.normal (text x.program.source.pattern),w) :=
      RegExpTextSeparator.internal x.scope x.id x.program.source true w
    have built := RegExpConstructor.construct_iff.mp call
    exact ⟨start.1,start.2,.normal visit.result (.normal chosen built),w,visit,chosen,built⟩
  next => cases ok

structure Applied (x : Site) (h : World) (s : Text) (j : ObjectId) (t : World) : Prop where
  steps : RegExpSplit.Applied (ops x) h (.object x.id) (text s) .undef (.normal (.object j),t)
  order : ∃ u fs v m y, SpeciesConstructor.Selected (ops x).realm.species h x.id
      (.normal ctor,u) ∧
    RegExpFlags.Accessed (ops x).realm.species.getter (ops x).realm.flagsGetter
      (ops x).realm.species.fuel u x.id Strings.Protocol.flags (.normal (text fs),v) ∧
    Cloned x v (RegExpSplit.sticky fs) m y ∧
    RegExpSplit.Collected (ops x) s fs .undef m y (.normal (.object j),t)

theorem applied (ok : RegExpSplitCollect.run (ops x) h x.id s .undef = some (j,t)) :
    Applied x h s j t := by
  obtain ⟨⟨c,u,fs,v,m,y,pick,read,buildEq,done⟩,step⟩ := RegExpSplitCollect.executed ok
  obtain ⟨yes,_,proof⟩ := cloned (x := x) buildEq
  subst c
  exact ⟨step,u,fs,v,m,y,pick,read,proof,done⟩

end JsProof.Test262.RegExpSplitIsRegExp

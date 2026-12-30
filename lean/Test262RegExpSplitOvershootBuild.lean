import Test262RegExpSplitOvershootMatcher

/-! A user constructor runs even with the sticky string undefinedy.
Its explicit object return replaces the temporary receiver. -/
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

def provide : RegExpMatch.Callback Unit := fun _ h _ _ => do
  let (i,t) ← makeSplitter h
  return (.normal ⟨i,none,none⟩,t)

def build (x : Chain) : RegExpMatch.Construct := fun h c i f =>
  if c = x.fn then RegExpMatch.custom c () provide h i f else none

def ops (x : Chain) (n : Nat) : RegExpSplit.Ops State :=
  let lib := RegExpMatch.operations {} (some x.fn) (build x)
  ⟨{lib with species := selection x},fun m => exec n m.id,1,fun _ => 2,512⟩

def Factory (x : Chain) (h : World) (i : ObjectId) (m : Matcher) (t : World) :=
  RegExpMatch.Custom x.fn () provide h i invalid (.normal m,t) ∧
  ∃ p u j v, Get StringScripts.getter h x.fn RegExpConstructor.protoKey (.object x.fn) 3
      (.normal (.object p),u) ∧
    u.allocate (proto p) = (j,v) ∧ u.node j = none ∧ v.node j = some (proto p) ∧
    Made v m.id t ∧ m.pattern = none ∧ m.flags = none ∧ j ≠ m.id

theorem built (ok : build x h x.fn i invalid = some (.normal m,t)) :
    Factory x h i m t := by
  rw [build,ite_eq_left rfl] at ok
  have produced := RegExpMatch.custom_iff.mp ok
  refine ⟨produced,?_⟩
  obtain ⟨p,u,j,v,readFn,alloc,free,node,ran⟩ := produced
  unfold provide at ran
  obtain ⟨⟨k,w⟩,hit,done⟩ := Assign.bind_some_iff.mp ran
  cases done
  have fresh := made hit
  refine ⟨p,u,j,v,readFn,alloc,free,node,fresh,rfl,rfl,?_⟩
  obtain ⟨_,_,_,_,_,unused,_⟩ := fresh
  change j ≠ k
  intro eq
  subst k
  rw [node] at unused
  cases unused

def start (a : Accessor) (h : World) : Option (Chain × Matcher × World) := do
  let (x,t) ← choose a h
  if search t a.id Strings.Protocol.flags 3 = some none then
    let (.normal m,v) ← build x t x.fn a.id invalid | none
    return (x,m,v)
  else none

def Started (a : Accessor) (h : World) (x : Chain) (m : Matcher) (v : World) :=
  ∃ t, Chosen a h x t ∧ Search t a.id Strings.Protocol.flags 3 none ∧
    Factory x t a.id m v ∧ build x t x.fn a.id invalid = some (.normal m,v)

theorem started (ok : start a h = some (x,m,v)) : Started a h x m v := by
  unfold start at ok
  obtain ⟨⟨y,t⟩,init,ok⟩ := Assign.bind_some_iff.mp ok
  dsimp only at ok
  split at ok
  next absent =>
    obtain ⟨_,run,ok⟩ := Assign.bind_some_iff.mp ok
    split at ok
    next => cases ok; exact ⟨t,chosen init,search_iff.mpr absent,built run,run⟩
    next => cases ok
  next => cases ok

end JsProof.Test262.RegExpSplitOvershoot

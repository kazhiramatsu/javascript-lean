import Test262RegExpSplitOvershootSpecies

/-! Source order is getter, setter, then concise exec. The body of
the setter is empty. The getter returns the safe integer in source
and exec constructs a fresh, empty result array every time. -/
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
open RegExpSplitDynamic (Body callback Executed called base)
open RegExpCallback (install dispatch)

def getterId (i : ObjectId) := i+1
def setterId (i : ObjectId) := i+2
def methodId (i : ObjectId) := i+3

def splitter (i : ObjectId) :=
  proto 0 [(lastKey,.accessor (some (getterId i)) (some (setterId i)) true true),
    (execKey,.fresh (.object (methodId i)))]

def makeSplitter (h : World) : Option (ObjectId × World) :=
  let (i,t) := h.allocate (proto 0)
  let (f,u) := t.allocate fnObject
  let (g,v) := u.allocate fnObject
  let (m,y) := v.allocate fnObject
  if f = getterId i ∧ g = setterId i ∧ m = methodId i then some (i,y.setNode i (splitter i))
  else none

def Made (h : World) (i : ObjectId) (w : World) :=
  ∃ t u v y, h.allocate (proto 0) = (i,t) ∧ h.node i = none ∧
    t.allocate fnObject = (getterId i,u) ∧ t.node (getterId i) = none ∧
    u.allocate fnObject = (setterId i,v) ∧ u.node (setterId i) = none ∧
    v.allocate fnObject = (methodId i,y) ∧ v.node (methodId i) = none ∧
    w = y.setNode i (splitter i)

theorem made (hit : makeSplitter h = some (i,t)) : Made h i t := by
  unfold makeSplitter at hit
  dsimp only at hit
  split at hit
  next ok =>
    obtain ⟨first,second,third⟩ := ok
    cases hit
    let a := (h.allocate (proto 0)).2
    let b := (a.allocate fnObject).2
    let c := (b.allocate fnObject).2
    refine ⟨a,b,c,(c.allocate fnObject).2,rfl,h.allocate_fresh (proto 0),?_,?_,?_,?_,?_,?_,rfl⟩
    · rw [← first]
    · rw [← first];exact a.allocate_fresh fnObject
    · rw [← second]
    · rw [← second];exact b.allocate_fresh fnObject
    · rw [← third]
    · rw [← third];exact c.allocate_fresh fnObject
  next => cases hit

def getCursor (n : Nat) (i : ObjectId) : Calls State := fun f v args h =>
  if f = getterId i ∧ v = .object i ∧ args = [] then
    (.normal (.primitive (.number (.ofNat n))),h)
  else (.typeError,h)

def setCursor (i : ObjectId) : Calls State := fun f v args h =>
  if f = setterId i ∧ v = .object i ∧ args.length = 1 then (.normal .undef,h)
  else (.typeError,h)

def body : Body := ⟨[],.array []⟩
def exec (n : Nat) (i : ObjectId) : RegExpExec.Ops State :=
  let lib := install base (methodId i) (callback body)
  {lib.exec with getter := getCursor n i, setter := setCursor i}

theorem accessors (n : Nat) (i : ObjectId) (h : World) (v : Objects.Value) :
    getCursor n i (getterId i) (.object i) [] h = (.normal (.primitive (.number (.ofNat n))),h) ∧
    setCursor i (setterId i) (.object i) [v] h = (.normal .undef,h) := by
  rw [getCursor,setCursor,ite_eq_left ⟨rfl,rfl,rfl⟩,ite_eq_left ⟨rfl,rfl,rfl⟩]
  exact ⟨rfl,rfl⟩

theorem invoked (run : RegExpExec.call (exec n i) i s (.object (methodId i)) h = some out) :
    Executed ⟨.object i,[text s]⟩ (.array []) h [] out := by
  have hit : RegExpExec.call (exec n i) i s (.object (methodId i)) h =
      callback body h (.object i) [text s] :=
    (dispatch base (methodId i) (callback body) h _ _).2
  rw [hit] at run
  exact called run

end JsProof.Test262.RegExpSplitOvershoot

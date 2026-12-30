import Test262RegExpSplitSwapLimit

/-! The ordinary species constructor is unchanged. The split
request uses the new arrow only if actual property lookup on
the clone finds that function after conversion. -/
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

structure Site where
  source : Source
  pattern : Literal
  receiver : ObjectId
  scope : StringFlags.Scope
  lim : Limit

def Site.prior (x : Site) := RegExpTextSeparator.ops x.scope x.source x.pattern

def exec (x : Site) (m : Matcher) : RegExpExec.Ops State :=
  let base : Objects.RegExpMatches.Ops State :=
    ⟨x.prior.exec m,StringFlags.accessor,1,fun _ => 1⟩
  (install base x.lim.arrow RegExpFlagSwap.arrow).exec

def ops (x : Site) : RegExpSplit.Ops State :=
  {x.prior with realm.strings := strings x.lim,exec := exec x}

def replacement (x : Site) : Found :=
  ⟨StringFlags.prototype,.data (.object x.lim.arrow) true false true⟩

def inherited (x : Site) (m : Matcher) (h : World) :=
  decide (search h m.id execKey (exec x m).fuel = some (some (replacement x)))

def Reachable (x : Site) (m : Matcher) (h : World) :=
  RegExpExec.Read (exec x m) h m.id execKey (.normal (.object x.lim.arrow),h) ∧
  ∀ s, RegExpExec.call (exec x m) m.id s (.object x.lim.arrow) h =
    some (.normal (.primitive .null),h) ∧
    RegExpExec.Executes (exec x m) h m.id s (.normal none,h)

theorem reachable (ok : inherited x m h = true) : Reachable x m h := by
  have good := of_decide_eq_true ok
  have read : RegExpExec.Read (exec x m) h m.id execKey (.normal (.object x.lim.arrow),h) := by
    apply RegExpExec.read_iff.mp
    rw [RegExpExec.get,Objects.get,good]
    rfl
  refine ⟨read,?_⟩
  intro s
  let base : Objects.RegExpMatches.Ops State := ⟨x.prior.exec m,StringFlags.accessor,1,fun _ => 1⟩
  obtain ⟨callable,call⟩ :=
    RegExpCallback.dispatch base x.lim.arrow RegExpFlagSwap.arrow h (.object m.id) [text s]
  exact ⟨call,.normal read (.user callable (.normal call rfl))⟩

def request (x : Site) (m : Matcher) (s f : Text) (i : ObjectId) :=
  RegExpSplit.request (ops x) s f m i (RegExpSplit.uint (.ofNat x.lim.n))

def perform (x : Site) (m : Matcher) (s f : Text) (i : ObjectId) (h : World) : Option World := do
  if (RegExpCursor.Method.exec.lookup m.id).check h && decide (x.lim.arrow ≠ builtinExec) then
    let u ← numeric x.lim h
    if inherited x m u then
      let (.normal (.object j),t) ← RegExpSplit.start (exec x m)
        (request x m s f i) ((ops x).iterations s) u | none
      if i = j then some t else none
    else none
  else none

structure Performed (x : Site) (m : Matcher) (s f : Text) (i : ObjectId) (h t : World) : Prop where
  before : (RegExpCursor.Method.exec.lookup m.id).Read h
  changed : x.lim.arrow ≠ builtinExec
  after : ∃ u, Converted x.lim h u ∧ Reachable x m u ∧ RegExpSplit.Started (exec x m)
    (request x m s f i) ((ops x).iterations s) u (.normal (.object i),t)
  restricted : RegExpSplit.Restricted (ops x) s f m i (.object x.lim.owner) h
    (.normal (.object i),t)

theorem performed (ok : perform x m s f i h = some t) : Performed x m s f i h t := by
  unfold perform at ok
  split at ok
  next pre =>
    obtain ⟨method,ne⟩ := Bool.and_eq_true_iff.mp pre
    obtain ⟨u,cast,tail⟩ := Assign.bind_some_iff.mp ok
    split at tail
    next lookup =>
      obtain ⟨_,ran,done⟩ := Assign.bind_some_iff.mp tail
      split at done
      next j eq =>
        split at done
        next same =>
          cases done
          subst j
          have start := RegExpSplit.start_iff.mp ran
          have conv := converted cast
          refine ⟨Lookup.read method,of_decide_eq_true ne,⟨u,conv,reachable lookup,start⟩,?_⟩
          rw [RegExpSplit.Restricted,ite_eq_right (by intro impossible; cases impossible)]
          exact .normal conv.cast start
        next => cases done
      next => cases done
    next => cases tail
  next => cases ok

end JsProof.Test262.RegExpSplitSwap

import Test262ErrorSequenceRealm

/-!
The proxy throws on the presence test, so its unsupported Get is unreachable. The second attempt finds an accessor without invoking it during HasProperty. Get then calls it once. Both throw the original harness object and keep the already converted message, before writing any cause.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErrorSequence
open JsProof.Values JsProof.Objects
open Objects.Conversion (toStringKey valueOfKey)
open Objects.ErrorText (messageKey)
open ErrorCause (causeKey hidden)
open GlobalVisibility (ascii varKey)
open ErrorRender (text)

def withMessage (h : Store) (i : ObjectId) (p : ObjectId) (m : Text) :=
  h.setNode i (ErrorRender.make p (some m))

theorem initialized {h t : Store} {op : Strings.Ops (List Event)}
    (given : v ≠ Objects.Value.undef) (converted : Strings.toText op h v = some (.normal m,t))
    (node : t.node i = some (ErrorRender.make p none)) :
    ErrorAbrupt.initMessage op h i v = some (.normal (),withMessage t i p m) := by
  rw [ErrorAbrupt.initMessage,ite_eq_right given,converted]
  dsimp only [Option.bind_eq_bind,Option.bind,Outcome.bind]
  rw [node]
  rfl

def beforeCause (h : Store) (s : Labels) := withMessage (allocate h 4) h.nodes.length 4 s.message

theorem text_first (h : Store) (s : Labels) (ok : Strings.allowed s.message = true) :
    ErrorAbrupt.initMessage (ops s) (allocate h 4) h.nodes.length (text s.message) =
      some (.normal (),beforeCause h s) := by
  refine initialized (by intro e;cases e) ?_ (h.node_allocate (ErrorRender.make 4 none))
  refine Strings.coerce_iff.mpr (.value (x:=text s.message) rfl ?_)
  change (if Strings.allowed s.message then some (Objects.Completion.normal s.message) else none) = _
  rw [ok];rfl

def stageOne (s : Labels) := beforeCause (realm s) s
def stopOne (s : Labels) := (fail (stageOne s) .has s.first).2
def stageTwo (s : Labels) := beforeCause (stopOne s) s
def stopTwo (s : Labels) := (fail (stageTwo s) .read s.second).2

theorem trapped (s : Labels) :
    Proxies.Presence.Executed (proxy s) (stageOne s) 21 causeKey
      (.throwValue (.object (stageOne s).nodes.length),stopOne s) ∧
    ErrorCause.install (access s) (stageOne s) i (.object 21) =
      some (.throwValue (.object (stageOne s).nodes.length),stopOne s) := by
  have failAt : Proxies.Presence.run (proxy s) (stageOne s) 21 causeKey =
      some (.throwValue (.object (stageOne s).nodes.length),stopOne s) := rfl
  exact ⟨Proxies.Presence.run_iff.mp failAt,ErrorCause.has_abrupt (ops:=access s) (h:=stageOne s) (j:=21) (t:=stopOne s) (e:=.object (stageOne s).nodes.length) failAt i⟩

theorem getter (s : Labels) :
    (access s).has (stageTwo s) 25 causeKey = some (.normal true,stageTwo s) ∧
    Get (onRead s) (stageTwo s) 25 causeKey (.object 25) (stageTwo s).nodes.length
      (.throwValue (.object (stageTwo s).nodes.length),stopTwo s) ∧
    ErrorCause.install (access s) (stageTwo s) i (.object 25) =
      some (.throwValue (.object (stageTwo s).nodes.length),stopTwo s) := by
  have yes : (access s).has (stageTwo s) 25 causeKey = some (.normal true,stageTwo s) := rfl
  have read : (access s).get (stageTwo s) 25 causeKey =
      some (.throwValue (.object (stageTwo s).nodes.length),stopTwo s) := rfl
  exact ⟨yes,get_iff.mpr read,ErrorCause.get_abrupt yes read _⟩

def Preserved (h : Store) (i : ObjectId) (msg : Text) :=
  h.node i = some (ErrorRender.make 4 (some msg)) ∧
  (ErrorRender.make 4 (some msg)).own causeKey = none

def Exception (h : Store) (i : ObjectId) (reason : Text) :=
  h.node i = some (ErrorAbrupt.testError reason) ∧
  Get (fun _ _ _ m => (.typeError,m)) h i (varKey "constructor") (.object i) 2
    (.normal (.object ErrorAbrupt.testCtor),h)

def Both (s : Labels) :=
  let a := (realm s).nodes.length
  let b := (stageOne s).nodes.length
  let c := (stopOne s).nodes.length
  let d := (stageTwo s).nodes.length
  run s (realm s) (text s.message) (.object 21) = some (.throwValue (.object b),stopOne s) ∧
  run s (stopOne s) (text s.message) (.object 25) = some (.throwValue (.object d),stopTwo s) ∧
  (stopOne s).extra = [.has] ∧ (stopTwo s).extra = [.has,.read] ∧
  Preserved (stopTwo s) a s.message ∧ Preserved (stopTwo s) c s.message ∧
  Exception (stopTwo s) b s.first ∧ Exception (stopTwo s) d s.second ∧ b ≠ d

theorem both (s : Labels) (ok : Strings.allowed s.message = true) : Both s := by
  refine ⟨?_,?_,rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,get_iff.mpr rfl⟩,⟨rfl,get_iff.mpr rfl⟩,?_⟩
  · exact no_iterator (text_first _ s ok) (trapped s).2 finish
  · exact no_iterator (text_first _ s ok) (getter s).2.2 finish
  · change 40 ≠ 42
    decide

end JsProof.Test262.ErrorSequence

import Test262ErrorSequenceAccess

/-!
The string method and cause getter append arbitrary labels to the same sequence. The proof checks the post-heaps after each hook, identity of the stored cause, and both message reads from the final heap.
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

def firstEvent (s : Labels) := event (allocate (realm s) 4) (.push s.first)
def msg (s : Labels) := withMessage (firstEvent s) (realm s).nodes.length 4 s.message
def secondEvent (s : Labels) := event (msg s) (.push s.second)
def result (s : Labels) := (secondEvent s).setNode (realm s).nodes.length
  ((ErrorRender.make 4 (some s.message)).put causeKey (hidden (.object 29)))

theorem first_push (s : Labels) (ok : Strings.allowed s.message = true) :
    Strings.toText (ops s) (allocate (realm s) 4) (.object 30) =
      some (.normal s.message,firstEvent s) ∧
    ErrorAbrupt.initMessage (ops s) (allocate (realm s) 4) (realm s).nodes.length (.object 30) =
      some (.normal (),msg s) := by
  have cast : Strings.toText (ops s) (allocate (realm s) 4) (.object 30) =
      some (.normal s.message,firstEvent s) := by
    refine Strings.coerce_iff.mpr (.value (x:=text s.message) (Conversion.Exotic.run_iff.mp rfl) ?_)
    change (if Strings.allowed s.message then some (Objects.Completion.normal s.message) else none) = _
    rw [ok];rfl
  exact ⟨cast,initialized (p:=4) (by intro e;cases e) cast rfl⟩

theorem next_push (s : Labels) :
    (access s).has (msg s) 27 causeKey = some (.normal true,msg s) ∧
    Get (onRead s) (msg s) 27 causeKey (.object 27) (msg s).nodes.length
      (.normal (.object 29),secondEvent s) ∧
    ErrorCause.Installed (access s) (msg s) (realm s).nodes.length (.object 27)
      (.normal (),result s) :=
  ⟨rfl,get_iff.mpr rfl,ErrorCause.install_iff.mp rfl⟩

def InOrder (s : Labels) :=
  let i := (realm s).nodes.length
  run s (realm s) (.object 30) (.object 27) = some (.normal (.object i),result s) ∧
  (msg s).extra = [.push s.first] ∧
  (result s).extra = [.push s.first,.push s.second] ∧
  Get (onRead s) (result s) i messageKey (.object i) 1 (.normal (text s.message),result s) ∧
  Get (onRead s) (result s) i causeKey (.object i) 1 (.normal (.object 29),result s) ∧
  Get (onRead s) (result s) 29 messageKey (.object 29) 1 (.normal (text s.cause),result s)

theorem ordered (s : Labels) (ok : Strings.allowed s.message = true) : InOrder s :=
  ⟨phases_iff.mpr (.normal (first_push s ok).2
      (.normal (next_push s).2.2 (by rfl))),
    rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

def Pushed (s : Labels) (expected : List Text) :=
  InOrder s ∧ expected = [s.first,s.second]

theorem order_iff (ok : Strings.allowed s.message = true) :
    Pushed s xs ↔ xs = [s.first,s.second] :=
  ⟨And.right,fun eq => ⟨ordered s ok,eq⟩⟩

end JsProof.Test262.ErrorSequence

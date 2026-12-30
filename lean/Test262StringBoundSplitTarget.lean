import Test262StringBoundSplitEval

/-! Use the global's actual conversion path, including @@toStringTag
and the standard Object method. Then convert the limit through the
installed callable before splitting and allocating the result array. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringBoundSplit
open StringBoundGlobal
open Objects
open Values (Text Datum)
open StringScripts (World State getter proto)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolved)
open BoxedBrand (link)

open StringSplitOrder (Methods)

open StringSplitTagged (ops library)
open StringSplitOrder (Log uint)
open StringPatternValues (Allocated allocated)

def text (s : Text) := Objects.Value.primitive (.text s)
def number (n : Nat) := Objects.Value.primitive (.number (.ofNat n))

def target (ms : Methods) (h : World) (r sep lim : Objects.Value) :
    Option (Outcome State Objects.Value) := do
  let (.normal none,t) ← Strings.Protocol.run .es2025 (library ms) ⟨.split,r,sep,lim⟩ h | none
  let (log,.normal xs) ← Strings.SplitOrder.run uint (ops ms) t r sep lim | none
  let (a,w) ← StringPatternValues.literal log.heap (xs.map Datum.text)
  return (.normal (.object a.id),w)

def Called (ms : Methods) (h : World) (r sep lim : Objects.Value) (j : ObjectId) (w : World) :=
  ∃ t log xs a,
    Strings.Protocol.Executed .es2025 (library ms) ⟨.split,r,sep,lim⟩ h (.normal none,t) ∧
    Strings.SplitOrder.Executed uint (ops ms) t r sep lim log (.normal xs) ∧
    Allocated log.heap (xs.map Datum.text) a w ∧ a.id = j

theorem called (ok : target ms h r sep lim = some (.normal (.object j),w)) :
    Called ms h r sep lim j w := by
  obtain ⟨out,gate,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next t =>
    obtain ⟨reply,call,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next log xs =>
      obtain ⟨⟨a,u⟩,made,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact ⟨t,log,xs,a,Strings.Protocol.run_iff.mp gate,Strings.SplitOrder.execute_iff.mp call,
        allocated made,rfl⟩
    next => cases rest
  next => cases rest

def dispatch (ms : Methods) : BoundForward.Call State := fun h id r args => do
  guard (id = Method.split.target)
  let [sep,lim] := args | none
  target ms h r sep lim

def invoke (f : Frame) (q : Text) :=
  (frame .split).invoke (dispatch f.methods) f.heap .undef [text q,f.limit]

def Invoked (f : Frame) (q : Text) (j : ObjectId) (w : World) :=
  Called f.methods f.heap global (text q) f.limit j w ∧
    ∀ self, (frame .split).invoke (dispatch f.methods) f.heap self [text q,f.limit] =
      some (.normal (.object j),w)

theorem invoked (ok : invoke f q = some (.normal (.object j),w)) : Invoked f q j w := by
  have hit : target f.methods f.heap global (text q) f.limit = some (.normal (.object j),w) := ok
  exact ⟨called hit,fun _ => ok⟩

end JsProof.Test262.StringBoundSplit

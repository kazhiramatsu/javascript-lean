import Test262RegExpDuckApplyTarget

/-! The target is a known function, the receiver is kept unchanged,
and the actual list is read from a newly allocated one-element array.
Even abrupt returns are linked back to Reflect.apply. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3900000
namespace JsProof.Test262.RegExpDuckApply
open Objects
open Values (Text Number)
open StringScripts (World State)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpDuck (Instance construct Constructed constructed dispatch basePaths initial
  reflectId applyId flag FlagRead flag_read advances Advances advances_read
  Completed completed finished)
open RegExpExecMatrix (Row Signed Hook setup Prepared prepared)
open RegExpIterator (globalId)
open RegExpExec (lastKey)
open PrimitiveHome (key)
open Objects.FunctionDispatch.Effects (provide Collected collected_iff applyWith)

def array (s : Text) : Object :=
  (Arrays.literal (some 1) [some (.primitive (.text s))]).getD {}

theorem literal (s : Text) :
    Arrays.literal (some 1) [some (.primitive (.text s))] = some (array s) := rfl

def ops : ArraySearch.Ops State :=
  ArraySearch.ordinary StringScripts.getter (fun _ _ => none) fun h v =>
    match v with
    | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
    | _ => none

def enabled (m : Method) (_ : World) (i : ObjectId) : Bool := decide (i = m.id)

def arguments (x : Instance) (hook : Option Hook) (m : Method)
    (h : World) (s : Text) : Option (Outcome State Objects.Value) := do
  if resolve h applyPaths then
    let (i,t) := h.allocate (array s)
    let (.normal [.primitive (.text arg)],u) ← provide ops 1 t i | none
    if arg = s then invoke x hook m u m.id (.object x.id) [.primitive (.text arg)] else none
  else none

def Applied (x : Instance) (hook : Option Hook) (m : Method)
    (h : World) (s : Text) (out : Outcome State Objects.Value) :=
  Resolved h applyPaths ∧
  ∃ i t u, Arrays.literal (some 1) [some (.primitive (.text s))] = some (array s) ∧
    h.allocate (array s) = (i,t) ∧ h.node i = none ∧ t.node i = some (array s) ∧
    Collected ops t i 1 [.primitive (.text s)] u ∧
    applyWith .reflect (enabled m) ops 1 (invoke x hook m) t (.object m.id)
      (.object x.id) (.object i) = some out ∧ Called x hook m u s out

theorem applied (ok : arguments x hook m h s = some out) : Applied x hook m h s out := by
  unfold arguments at ok
  split at ok
  next path =>
    obtain ⟨_,list,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next arg u =>
      split at rest
      next same =>
        subst arg
        have steps := collected_iff.mp list
        refine ⟨resolved path,_,_,u,literal s,rfl,h.allocate_fresh (array s),h.node_allocate _,
          steps,?_,called rest⟩
        have on : enabled m (h.allocate (array s)).2 m.id = true := decide_eq_true rfl
        rw [steps.call on]
        exact rest
      next => cases rest
    next => cases rest
  next => cases ok

end JsProof.Test262.RegExpDuckApply

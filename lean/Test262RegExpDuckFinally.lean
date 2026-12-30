import Test262RegExpDuckForward

/-! The finally branch sees the post-exec heap even when exec throws.
A normal finally preserves the pending completion. A failed strict Set
overrides it and retains all previous changes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
namespace JsProof.Test262.RegExpDuck
open Objects
open Values (Text Number)
open StringScripts (World State proto)
open StringMatchIterator (ctor builtinExec)
open RegExpIterator (symbolId globalId functionPrototype)
open RegExpExec (lastKey execKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpCopy (Pair Request copied Cloned cloned)
open RegExpExecMatrix (Signed Hook operations)
open PrimitiveHome (key)
open BoxedBrand (link)
open Objects.RegExpQuery (strictWrite Written strict_iff)
open Outcome (after Follows)

def writer (x : Instance) : RegExpExec.Ops State :=
  ⟨RegExpSteps.ops.strings,getter x,StringScripts.getter,3,fun _ _ => false,fun _ _ _ => none⟩

def back (x : Instance) (h : World) (pending : Objects.Completion Objects.Value) :
    Option (Outcome State Objects.Value) := do
  if (holder x).check h then
    let (v,t) ← StringMutation.read h x.pair.j lastKey
    after (strictWrite (writer x) t x.id v) fun _ u => some (pending,u)
  else none

def Back (x : Instance) (h : World) (pending : Objects.Completion Objects.Value)
    (out : Outcome State Objects.Value) :=
  (holder x).Read h ∧ ∃ v,
    Get StringScripts.getter h x.pair.j lastKey (.object x.pair.j) 3 (.normal v,h) ∧
    Follows (Written (writer x) h x.id v) (fun _ u result => (pending,u) = result) out

theorem copied_back (ok : back x h pending = some out) : Back x h pending out := by
  unfold back at ok
  split at ok
  next seen =>
    obtain ⟨⟨v,t⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
    have same := RegExpExecReuse.preserved read
    subst t
    refine ⟨Lookup.read seen,v,StringMutation.read_iff.mp read,?_⟩
    exact (Outcome.after_iff (run := fun _ u => some (pending,u)) (fun _ => strict_iff)
      fun _ _ => ⟨Option.some.inj,congrArg some⟩).mp rest
  next => cases ok

theorem write_failure (pending : Objects.Completion Objects.Value)
    (read : (holder x).Read h)
    (value : Get StringScripts.getter h x.pair.j lastKey (.object x.pair.j) 3 (.normal v,h))
    (refused : Set StringScripts.getter h x.id lastKey v (.object x.id) 3 (.normal false,t)) :
    Back x h pending (.typeError,t) :=
  ⟨read,v,value,.typeError (.normal refused rfl)⟩

def unwind (x : Instance) (c : Objects.Completion Objects.Value) (h : World) := do
  let (b,t) ← advances x h
  if b then back x t c else some (c,t)

inductive Unwound (x : Instance) (c : Objects.Completion Objects.Value) (h : World) :
    Outcome State Objects.Value → Prop where
  | plain : Advances x h false t → Unwound x c h (c,t)
  | copied : Advances x h true t → Back x t c out → Unwound x c h out

theorem unwound (ok : unwind x c h = some out) : Unwound x c h out := by
  obtain ⟨⟨b,t⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
  cases b with
  | false => cases rest; exact .plain (advances_read read)
  | true => exact .copied (advances_read read) (copied_back rest)

def delegate (x : Instance) (hook : Option Hook) (s : Text) (h : World) := do
  let t ← copyIn x h
  let (c,u) ← intrinsic x hook s t
  unwind x c u

def Delegated (x : Instance) (hook : Option Hook) (s : Text) (h : World)
    (out : Outcome State Objects.Value) :=
  ∃ t c u, CopiedIn x h t ∧ Intrinsic x hook s t (c,u) ∧ Unwound x c u out

theorem delegated (ok : delegate x hook s h = some out) : Delegated x hook s h out := by
  obtain ⟨t,held,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨c,u⟩,ran,done⟩ := Assign.bind_some_iff.mp rest
  exact ⟨t,c,u,copied_in held,intrinsic_call ran,unwound done⟩

end JsProof.Test262.RegExpDuck

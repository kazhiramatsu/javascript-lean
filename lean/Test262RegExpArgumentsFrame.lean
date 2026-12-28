import Test262RegExpArgumentsExec
import Test262RegExpExecArguments

/-! An ordinary zero-formal callback writes its arguments object to
a captured mutable binding and falls off the end. With no formals,
the parameter map is empty. In both modes, the only exposed keys
are length and integer indices. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpArguments
open Objects
open StringScripts (World)
open RegExpClosures (write localVar read_back)
open RegExpCallback (Action Reply)
open RegExpReplace (parameters)

def frame (h : World) (args : List Objects.Value) := h.allocate (Arguments.visible 0 args)

def capture (name : String) : Action := fun h _ args =>
  if args.length ≤ Arrays.maxLength then
    let (i,t) := frame h args
    some (.normal .undef,write t name (.object i))
  else none

structure Captured (name : String) (h : World) (args : List Objects.Value) (out : Reply) :
    Prop where
  size : args.length ≤ Arrays.maxLength
  state : ∃ i t, frame h args = (i,t) ∧ h.node i = none ∧
    out = (.normal .undef,write t name (.object i)) ∧
    out.2.node i = some (Arguments.visible 0 args) ∧ localVar out.2 name = some (.object i)
  length : (Arguments.visible 0 args).own Assign.lengthKey = some (Arguments.size args.length)
  indices : ∀ j, j < Arrays.maxLength →
    (Arguments.visible 0 args).own (Assign.indexKey j) =
      (Arguments.atIndex args j).map Descriptor.fresh

theorem captured (ok : capture name h self args = some out) : Captured name h args out := by
  rw [capture] at ok
  split at ok
  next bound =>
    cases ok
    exact ⟨bound,⟨_,_,rfl,h.allocate_fresh (Arguments.visible 0 args),rfl,
      h.node_allocate (Arguments.visible 0 args),read_back _ _ _⟩,Arguments.initial_length _ _,
      fun j hj => Arguments.initial_index 0 args j bound hj⟩
  next => cases ok

theorem callback {lib : RegExpCallback.Library}
    (ok : (RegExpCallback.install lib fn (capture name)).exec.strings.conversion.call h
      (.object fn) .undef (parameters s m) = some out) :
    Captured name h (parameters s m) out ∧
      (parameters s m).length = m.captures.length + (if m.groups = .undef then 3 else 4) := by
  rw [(RegExpCallback.dispatch _ _ _ _ _ _).2] at ok
  exact ⟨captured ok,RegExpReplace.arity _ _⟩

end JsProof.Test262.RegExpArguments

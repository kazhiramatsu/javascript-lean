import Test262RegExpGroupView
import ObjectRegExpMatches
import Test262StringFlagsLookup

/-! String.prototype.match with a branded expression argument.
Resolve the method on the primitive, inherit @@match, run the flags
getter on the same receiver, then look up the intrinsic exec. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringMatchGroups
open Objects
open Values (Text)
open StringScripts (World State getter)
open PrimitiveHome (key)
open RegExpTrack (Instance flags)
open RegExpGroupView (extra)
open StringMatchIterator (builtinExec)
open Strings.Composition (text)

def fn := RegExpGroupView.initial.nodes.length
def methodKey := key "match"
def proto := 13

def initial : World :=
  let h := RegExpGroupView.initial
  let node := ((h.node proto).getD {}).put methodKey (BoxedBrand.link fn)
  ((h.setNode proto node).allocate (StringScripts.proto RegExpIterator.functionPrototype)).2

def scope (d : Bool) (x : Instance) : StringFlags.Scope :=
  {slots := [(x.receiver,flags d)]}

def ops (d : Bool) (x : Instance) : Objects.RegExpMatches.Ops State where
  exec := {RegExpTrack.methods (extra d) x with getter := StringFlags.getter (scope d x)}
  flagsGetter := StringFlags.accessor
  arrayPrototype := RegExpSteps.ops.arrayPrototype
  budget := fun s => s.length + 3

def hook (x : Instance) : RegExpMatch.Lookup :=
  ⟨x.receiver,StringScripts.matchKey,.object StringFlags.matcher⟩

def dispatch (d : Bool) (x : Instance) (h : World) (s : Text) : Option (World × World) := do
  let (.normal (.object id),a) ← get getter h proto methodKey (text s) 3 | none
  guard (decide (id = fn))
  guard ((hook x).check a)
  let (.normal (.primitive (.text f)),b) ← StringFlags.read (scope d x) a x.receiver
    Strings.Protocol.flags | none
  guard (decide (f = flags d))
  let (.normal (.object j),u) ← RegExpExec.get (ops d x).exec b x.receiver RegExpExec.execKey
    | none
  guard (decide (j = builtinExec))
  return (a,u)

structure Route (d : Bool) (x : Instance) (h : World) (s : Text) (a u : World) : Prop where
  method : Get getter h proto methodKey (text s) 3 (.normal (.object fn),a)
  symbol : (hook x).Read a
  steps : ∃ b, RegExpFlags.Accessed (ops d x).exec.getter (ops d x).flagsGetter
      (ops d x).exec.fuel a x.receiver Strings.Protocol.flags (.normal (text (flags d)),b) ∧
    RegExpExec.Read (ops d x).exec b x.receiver RegExpExec.execKey (.normal (.object builtinExec),u)

theorem dispatched (ok : dispatch d x h s = some (a,u)) : Route d x h s a u := by
  obtain ⟨⟨_,_⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next id _ eq =>
    cases eq
    obtain ⟨_,idOk,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,found,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨_,b⟩,read,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next f _ eq =>
      cases eq
      obtain ⟨_,flagsOk,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨⟨_,_⟩,exec,rest⟩ := Assign.bind_some_iff.mp rest
      split at rest
      next j _ eq =>
        cases eq
        obtain ⟨_,same,done⟩ := Assign.bind_some_iff.mp rest
        cases done
        have A := of_decide_eq_true (GeneratorMeta.guarded idOk)
        have B := of_decide_eq_true (GeneratorMeta.guarded flagsOk)
        have C := of_decide_eq_true (GeneratorMeta.guarded same)
        subst id f j
        exact ⟨get_iff.mpr first,RegExpMatch.Lookup.read (GeneratorMeta.guarded found),
          b,RegExpFlags.access_iff.mp read,RegExpExec.read_iff.mp exec⟩
      next => cases rest
    next => cases rest
  next => cases rest

end JsProof.Test262.StringMatchGroups

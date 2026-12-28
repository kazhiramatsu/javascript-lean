import Test262RegExpTemplateFactory
import ObjectRegExpSyntaxError

/-! Instantiate the named matcher with any admitted grammar.
RegExp(pattern) passes undefined for absent flags. Primitive inputs
skip the constructor identity shortcut. Literals start directly from
the intrinsic constructor. Both allocate before initialization. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNameCreate
open Objects
open Values (Text)
open StringScripts (World State getter)
open StringFlags (prototype)
open RegExpTemplate (Frame path)
open Objects.RegExpFault (Input)
open RegExpConstructor (raw Converted Written ready)
open RegExpMatch (resolve Resolved resolved)

structure Source where
  direct : Bool
  args : Input
  deriving Lean.ToExpr

abbrev Compiler := Text → Text → Option RegExpNames.Program

def ops (language : Compiler) : RegExpConstructor.Ops State :=
  {RegExpTemplate.factory with accepts := fun s f => (language s f).isSome}

def create (language : Compiler) (q : Source) (h : World) : Option (Frame × World) := do
  let x := q.args
  if resolve h (path q.direct) && (Strings.allowed x.pattern && Strings.allowed x.code) then
    let p ← language x.pattern x.code
    let (i,t) := h.allocate StringFlags.literal
    return (⟨i,x.pattern,x.code,p⟩,t)
  else none

def converted (language : Compiler) (q : Source) (h : World) (i : ObjectId) (t : World) :=
  let x := q.args
  let u := (h.allocate (raw prototype)).2
  Converted (ops language) u x.value (.normal x.pattern,u) ∧
  Converted (ops language) u x.options (.normal x.code,u) ∧
  Written (ops language) i x.pattern x.code u (.normal (ready i x.pattern x.code),t)

structure Created (language : Compiler) (q : Source) (h : World) (x : Frame) (t : World) : Prop where
  resolved : Resolved h (path q.direct)
  primitive : (ops language).strings.isRegExp h q.args.value = some (.normal false,h)
  fresh : h.node x.id = none
  object : t.node x.id = some StringFlags.literal
  newTarget : h.allocate StringFlags.literal = (x.id,t)
  complete : converted language q h x.id t
  inputs : x.source = q.args.pattern ∧ x.flags = q.args.code
  code : language q.args.pattern q.args.code = some x.pattern

theorem created (ok : create language q h = some (x,t)) :
    Created language q h x t := by
  dsimp only [create] at ok
  split at ok
  next good =>
    obtain ⟨names,size⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨p,compiled,last⟩ := Assign.bind_some_iff.mp ok
    cases last
    obtain ⟨pattern,flags⟩ := RegExpSyntaxError.converted (x := q.args) size
      (ops language) (h.allocate (raw prototype)).2
    have allowed : (ops language).accepts q.args.pattern q.args.code = true := by
      dsimp only [ops]
      rw [compiled]
      rfl
    exact ⟨resolved names,rfl,h.allocate_fresh StringFlags.literal,h.node_allocate StringFlags.literal,
      rfl,⟨RegExpConstructor.convert_iff.mp pattern,RegExpConstructor.convert_iff.mp flags,allowed,
        .normal (RegExpConstructor.set_zero h prototype getter 2) rfl⟩,⟨rfl,rfl⟩,compiled⟩
  next => cases ok

theorem Created.frame (ok : Created language q h x t) (old : h.node j = some o) :
    t.node j = some o := by
  have last : (h.allocate StringFlags.literal).2 = t := congrArg Prod.snd ok.newTarget
  rw [← last]
  exact Heap.allocate_preserves old _

end JsProof.Test262.RegExpNameCreate

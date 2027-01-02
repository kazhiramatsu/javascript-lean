import FlowClassRegExpCapture
import FlowClassRegExpFlagsAccess
import FlowTypedSpeciesSelect
import ObjectRegExpMatchAll

/-! Shared prelude for matchAll and split. Coerce the subject, select
    the species, read and coerce flags, then run the constructor. Preserve
    both the original flags and those passed to the chosen constructor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PatternClone
open Objects
open Values (Text Number)
open ObjectEffect (Code next)
open Effect (Implements)
open OrdinaryAccess (Dispatcher Dispatches)
open RegExpMatchAll (Matcher)
open ReplacementSchedule (proceed)
variable {S Q R : Type} {sys : System (Heap S) Q R}

structure Methods (S Q R : Type) where
  conversion : Coercion.Methods S Q R
  getter : Dispatcher S Q R
  construct : ObjectId → ObjectId → Text → Code S Q R Matcher

structure Models (sys : System (Heap S) Q R) (m : Methods S Q R) (ops : RegExpMatchAll.Ops S) :
    Prop where
  convert : Coercion.Models sys m.conversion ops.strings.conversion
  getter : Dispatches sys m.getter ops.species.getter
  construct : ∀ c i flags, Implements sys (m.construct c i flags) (fun h => ops.construct h c i flags)

variable {m : Methods S Q R} {ops : RegExpMatchAll.Ops S} {A : Type}

def build (m : Methods S Q R) (ops : RegExpMatchAll.Ops S) (i : ObjectId)
    (revise : Text → Text) (k : Text → Matcher → Code S Q R A) (c : ObjectId) :=
  next (FlagSchedule.access m.getter ops.flagsGetter ops.species.fuel i Strings.Protocol.flags)
    fun v => next (PatternActions.text m.conversion ops.strings v)
      fun flags => next (m.construct c i (revise flags)) (k flags)

theorem build_iff (ok : Models sys m ops) (i revise) (k : Text → Matcher → Code S Q R A)
    {f : Text → Matcher → ObjectEffect.Operation S A}
    (tail : ∀ flags r, Implements sys (k flags r) (f flags r)) (c : ObjectId) :
    Implements sys (build m ops i revise k c) fun h =>
      Outcome.after (RegExpFlags.access ops.species.getter ops.flagsGetter ops.species.fuel
        h i Strings.Protocol.flags) fun v t =>
        Outcome.after (Strings.toText ops.strings t v) fun flags u =>
          Outcome.after (ops.construct u c i (revise flags)) (f flags) := by
  intro h out t
  rw [build]
  refine proceed (FlagSchedule.access_iff ok.getter ..) ?_
  intro v
  refine proceed (PatternActions.text_iff (ops := ops.strings) ok.convert v) ?_
  intro flags
  exact proceed (ok.construct ..) (tail flags)

def enter (m : Methods S Q R) (ops : RegExpMatchAll.Ops S) (i : ObjectId) (arg : Objects.Value)
    (revise : Text → Text) (k : Text → Text → Matcher → Code S Q R A) :=
  next (PatternActions.text m.conversion ops.strings arg) fun s =>
    next (SpeciesSelection.select ops.species m.getter i) (build m ops i revise (k s))

theorem enter_iff (ok : Models sys m ops) (i arg revise) (k : Text → Text → Matcher → Code S Q R A)
    {f : Text → Text → Matcher → ObjectEffect.Operation S A}
    (tail : ∀ s flags r, Implements sys (k s flags r) (f s flags r)) :
    Implements sys (enter m ops i arg revise k) fun h =>
      Outcome.after (Strings.toText ops.strings h arg) fun s t =>
      Outcome.after (SpeciesConstructor.run ops.species t i) fun c u =>
      Outcome.after (RegExpFlags.access ops.species.getter ops.flagsGetter ops.species.fuel
        u i Strings.Protocol.flags) fun v b =>
      Outcome.after (Strings.toText ops.strings b v) fun flags a =>
      Outcome.after (ops.construct a c i (revise flags)) (f s flags) := by
  intro h out t
  rw [enter]
  refine proceed (PatternActions.text_iff (ops := ops.strings) ok.convert arg) ?_
  intro s
  exact proceed (SpeciesSelection.select_iff ok.getter i)
    (build_iff ok i revise (k s) (tail s))

end JsProof.Flow.PatternClone

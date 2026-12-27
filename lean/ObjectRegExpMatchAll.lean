import ObjectRegExpMatchOffset
import ObjectStringDispatch

/-! ECMA-262 (2025) §22.2.6.9. Each stage receives the previous
heap. Species selection precedes flags, but construction follows both
the flags read and its conversion. The constructor is explicit. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpMatchAll
open Values (Text)
open Outcome (after Follows Then)
open Strings.Protocol (flags)

variable {S : Type}

def build (ops : Ops S) (i : ObjectId) (s : Text) (c : ObjectId) (h : Heap S) :=
  after (RegExpFlags.access ops.species.getter ops.flagsGetter ops.species.fuel h i flags)
    fun v t => after (Strings.toText ops.strings t v) fun text u =>
      after (ops.construct u c i text) (finish ops i s text)

def Built (ops : Ops S) (i : ObjectId) (s : Text) (c : ObjectId) (h : Heap S) :=
  Follows (RegExpFlags.Accessed ops.species.getter ops.flagsGetter ops.species.fuel h i flags)
    fun v t => Follows (Strings.Coerced ops.strings t v .string ops.strings.codec.asText)
      fun text u => Then (ops.construct u c i text) (Finished ops i s text)

def start (ops : Ops S) (h : Heap S) (i : ObjectId) (arg : Value) :=
  after (Strings.toText ops.strings h arg) fun s t =>
    after (SpeciesConstructor.run ops.species t i) (build ops i s)

def Started (ops : Ops S) (h : Heap S) (i : ObjectId) (arg : Value) :=
  Follows (Strings.Coerced ops.strings h arg .string ops.strings.codec.asText) fun s t =>
    Follows (SpeciesConstructor.Selected ops.species t i) (Built ops i s)

def run (ops : Ops S) (h : Heap S) (receiver arg : Value) : Option (Outcome S Result) :=
  match receiver with
  | .object i => start ops h i arg
  | _ => some (.typeError,h)

def Applied (ops : Ops S) (h : Heap S) (receiver arg : Value) (out : Outcome S Result) :=
  match receiver with
  | .object i => Started ops h i arg out
  | _ => out = ((Completion.typeError : Completion Result),h)

variable {ops : Ops S} {h : Heap S} {i c : ObjectId} {s : Text} {receiver arg : Value}

theorem build_iff : build ops i s c h = some out ↔ Built ops i s c h out :=
  Outcome.after_iff (fun _ => RegExpFlags.access_iff) fun _ _ =>
    Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ =>
      Outcome.then_iff fun _ _ => finish_iff

theorem start_iff : start ops h i arg = some out ↔ Started ops h i arg out :=
  Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ =>
    Outcome.after_iff (fun _ => SpeciesConstructor.run_iff) fun _ _ => build_iff

theorem run_iff : run ops h receiver arg = some out ↔ Applied ops h receiver arg out := by
  cases receiver with
  | object => exact start_iff
  | primitive | symbol =>
    exact ⟨fun hit => (Option.some.inj hit).symm,fun eq => congrArg some eq.symm⟩

theorem unique (a : Applied ops h receiver arg x) (b : Applied ops h receiver arg y) :
    x = y := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem nonobject (yes : ∀ i, receiver ≠ .object i) (ops : Ops S) (h : Heap S) (arg : Value) :
    Applied ops h receiver arg (.typeError,h) := by
  cases receiver with
  | primitive | symbol => rfl
  | object i => exact False.elim (yes i rfl)

theorem failed_subject (error : Strings.toText ops.strings h arg = some (.throwValue e,t))
    (i : ObjectId) : Applied ops h (.object i) arg (.throwValue e,t) :=
  start_iff.mp (Outcome.abort error _)

theorem failed_species (text : Strings.toText ops.strings h arg = some (.normal s,t))
    (error : SpeciesConstructor.Selected ops.species t i (.typeError,u)) :
    Applied ops h (.object i) arg (.typeError,u) :=
  show Started ops h i arg (.typeError,u) from
    .normal (Strings.coerce_iff.mp text) (.typeError error)

theorem failed_constructor
    (found : RegExpFlags.Accessed ops.species.getter ops.flagsGetter ops.species.fuel
      h i flags (.normal v,t))
    (text : Strings.toText ops.strings t v = some (.normal codes,u))
    (error : ops.construct u c i codes = some (.throwValue e,w)) (s : Text) :
    Built ops i s c h (.throwValue e,w) :=
  .normal found (.normal (Strings.coerce_iff.mp text) (.thrown error))

end JsProof.Objects.RegExpMatchAll

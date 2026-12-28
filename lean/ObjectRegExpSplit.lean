import ObjectRegExpSplitLimit
import ObjectStringDispatch

/-! ECMA-262 (2025) §22.2.6.14. Read the original flags after
constructor selection. The constructor receives sticky flags, while
the full Unicode mode used for advancing is derived from the flags
actually read on the original receiver. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSplit
open Values (Text)
open Outcome (after Follows Then)
open Strings.Protocol (flags)
variable {S : Type} {ops : Ops S} {h : Heap S} {i c : ObjectId} {s : Text}
  {lim arg receiver : Value}

def sticky (f : Text) := if f.contains 121 then f else f ++ [121]

theorem sticky_old (yes : f.contains 121 = true) : sticky f = f := by rw [sticky,ite_eq_left yes]

theorem sticky_new (no : f.contains 121 = false) : sticky f = f ++ [121] := by
  rw [sticky,no];rfl

def build (ops : Ops S) (i : ObjectId) (s : Text) (lim : Value) (c : ObjectId) (h : Heap S) :=
  let r := ops.realm
  after (RegExpFlags.access r.species.getter r.flagsGetter r.species.fuel h i flags) fun v t =>
    after (Strings.toText r.strings t v) fun f u =>
      after (r.construct u c i (sticky f)) (collect ops s f lim)

def Built (ops : Ops S) (i : ObjectId) (s : Text) (lim : Value) (c : ObjectId) (h : Heap S) :=
  let r := ops.realm
  Follows (RegExpFlags.Accessed r.species.getter r.flagsGetter r.species.fuel h i flags) fun v t =>
    Follows (Strings.Coerced r.strings t v .string r.strings.codec.asText) fun f u =>
      Then (r.construct u c i (sticky f)) (Collected ops s f lim)

def enter (ops : Ops S) (h : Heap S) (i : ObjectId) (arg lim : Value) :=
  after (Strings.toText ops.realm.strings h arg) fun s t =>
    after (SpeciesConstructor.run ops.realm.species t i) (build ops i s lim)

def Entered (ops : Ops S) (h : Heap S) (i : ObjectId) (arg lim : Value) :=
  Follows (Strings.Coerced ops.realm.strings h arg .string ops.realm.strings.codec.asText) fun s t =>
    Follows (SpeciesConstructor.Selected ops.realm.species t i) (Built ops i s lim)

def run (ops : Ops S) (h : Heap S) (receiver arg lim : Value) : Option (Outcome S Value) :=
  match receiver with
  | .object i => enter ops h i arg lim
  | _ => some (.typeError,h)

def Applied (ops : Ops S) (h : Heap S) (receiver arg lim : Value) (out : Outcome S Value) :=
  match receiver with
  | .object i => Entered ops h i arg lim out
  | _ => out = ((Completion.typeError : Completion Value),h)

theorem build_iff : build ops i s lim c h = some out ↔ Built ops i s lim c h out :=
  Outcome.after_iff (fun _ => RegExpFlags.access_iff) fun _ _ =>
    Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ =>
      Outcome.then_iff fun _ _ => collect_iff

theorem enter_iff : enter ops h i arg lim = some out ↔ Entered ops h i arg lim out :=
  Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ =>
    Outcome.after_iff (fun _ => SpeciesConstructor.run_iff) fun _ _ => build_iff

theorem run_iff :
    run ops h receiver arg lim = some out ↔ Applied ops h receiver arg lim out := by
  cases receiver with
  | object => exact enter_iff
  | primitive | symbol =>
    exact ⟨fun eq => (Option.some.inj eq).symm,fun eq => congrArg some eq.symm⟩

theorem deterministic (first : Applied ops h receiver arg lim a)
    (second : Applied ops h receiver arg lim b) : a = b :=
  Option.some.inj ((run_iff.mpr first).symm.trans (run_iff.mpr second))

theorem nonobject (yes : ∀ i, receiver ≠ .object i) (ops : Ops S) (h : Heap S) (arg lim : Value) :
    Applied ops h receiver arg lim (.typeError,h) := by
  cases receiver with
  | primitive | symbol => rfl
  | object i => exact False.elim (yes i rfl)

theorem failed_subject (error : Strings.toText ops.realm.strings h arg = some (.throwValue e,t))
    (i : ObjectId) (lim : Value) : Applied ops h (.object i) arg lim (.throwValue e,t) :=
  enter_iff.mp (Outcome.abort error _)

theorem failed_constructor
    (found : RegExpFlags.Accessed ops.realm.species.getter ops.realm.flagsGetter
      ops.realm.species.fuel h i flags (.normal v,t))
    (text : Strings.toText ops.realm.strings t v = some (.normal f,u))
    (error : ops.realm.construct u c i (sticky f) = some (.throwValue e,w)) (s : Text) (lim : Value) :
    Built ops i s lim c h (.throwValue e,w) :=
  .normal found (.normal (Strings.coerce_iff.mp text) (.thrown error))

end JsProof.Objects.RegExpSplit

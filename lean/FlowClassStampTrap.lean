import FlowClassProxyGet
import Test262ClassStampProxy

/-! Handler lookup is distinct from the get trap. A trap appends the
    property key before reading the target, including on abrupt exits. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.StampFlow
open Values Objects Stamp
open Flow (Runs)
open Flow.Effect (Implements)

abbrev Choice := Objects.Completion (Option ObjectId)
abbrev Read := Objects.Completion Objects.Value

inductive Query where
  | find (handler : ObjectId)
  | apply (fn handler target : ObjectId) (k : Key) (receiver : Objects.Value)

inductive Result where
  | choice (value : Choice)
  | read (value : Read)

abbrev Probe := Flow.Plan View Query Result

def lookupBody (handler : ObjectId) : Probe Choice :=
  .read fun h =>
    match Objects.get Stamp.noCalls h handler getKey (.object handler) h.nodes.length with
    | some (.normal (.object id),next) => .write next (.done (.normal (some id)))
    | some (.normal (.primitive .undef),next) => .write next (.done (.normal none))
    | _ => .done (.throwValue .undef)

def trapBody (target : ObjectId) : Key → Probe Read
  | .symbol _ => .done (.throwValue .undef)
  | .string units => .read fun h =>
    .write {h with extra := h.extra ++ [units]}
      (Flow.ObjectEffect.lift fun w => some
        ((Objects.get Stamp.noCalls w target (.string units) (.object target) w.nodes.length).getD
          (.throwValue .undef,w)))

def handle : Flow.Expansion View Query Result
  | .find handler => (lookupBody handler).bind fun status => .done (.choice status)
  | .apply _ _ target k _ => (trapBody target k).bind fun status => .done (.read status)

abbrev inspect := Flow.plain handle

theorem lookupBody_iff (handler : ObjectId) :
    Implements inspect (lookupBody handler) (fun h => some (trapLookup h handler .read)) := by
  intro h out u
  dsimp only [lookupBody,trapLookup]
  rw [Runs.read_iff]
  cases Objects.get Stamp.noCalls h handler getKey (.object handler) h.nodes.length with
  | none => exact Implements.done _
  | some pair =>
    obtain ⟨completion,w⟩ := pair
    cases completion with
    | normal v =>
      cases v with
      | object =>
        rw [Runs.write_iff]
        exact Implements.done _
      | primitive d =>
        cases d
        all_goals
          first
          | exact Implements.done _
          | rw [Runs.write_iff]; exact Implements.done _
      | symbol => exact Implements.done _
    | _ => exact Implements.done _

theorem trapBody_iff (fid handler target : ObjectId) (key : Key) (receiver : Objects.Value) :
    Implements inspect (trapBody target key)
      (fun h => some (trapRead h fid handler target key receiver)) := by
  intro h out t
  cases key with
  | symbol => exact Implements.done _
  | string name =>
    rw [trapBody,Runs.read_iff,Runs.write_iff]
    exact Flow.ObjectEffect.atomic _

end JsProof.Test262.Classes.StampFlow

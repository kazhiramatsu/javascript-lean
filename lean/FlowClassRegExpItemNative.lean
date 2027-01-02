import FlowClassRegExpItemModel

/-! The admitted cursor operations preserve the original exec method
    and the flags getter chain. This is a property of this realm and
    these three operations, not of arbitrary RegExp instances. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpItems.ItemFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (State World)
open StringScripts.StringFlow (V Code fire fires)
open RegExpCursor (Context prepare Prepared)
open RegExpCursor.CursorFlow (setup setup_iff)
open RegExpMatch.AccessFlow (path_effect resolves)
open Values (Text)

def Native (c : Context) (flags : Text) (h : World) : Prop :=
  let d := driver c flags
  (∃ f, RegExpFlags.access d.ops.exec.getter d.flagsGetter d.ops.exec.fuel h c.id
      Strings.Protocol.flags = some (.normal (.primitive (.text f)),h)) ∧
    RegExpExec.get d.ops.exec h c.id RegExpExec.execKey = some (.normal (.object d.exec),h)

theorem native {p h} (ready : Prepared (start p).2 (start p).1.id p.setup h) :
    Native (start p).1 p.source.flags h := by
  have eq := prepared_iff.mpr ready
  let d := (prepare (start p).2 (start p).1.id p.setup).getD initial
  have same : h = d := by unfold d; rw [eq]; rfl
  rw [same]
  unfold d
  generalize p.setup = op
  cases op <;> exact ⟨⟨_,rfl⟩,rfl⟩

end JsProof.Test262.RegExpItems.ItemFlow

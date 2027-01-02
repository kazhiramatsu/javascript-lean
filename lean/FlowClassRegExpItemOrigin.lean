import FlowClassRegExpItemNative

/-! A successful object completion from the generic VM schedule also
    succeeds in the intrinsic-only array routine. The actual exec read
    and slot rule exclude a custom call returning an unrelated object. -/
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

open RegExpArrayResult (Driver single branch)
open Objects.RegExpMatches (choose request)

theorem single_path {d : Driver S} {h i s code j t}
    (read : RegExpExec.get d.ops.exec h i RegExpExec.execKey = some (.normal (.object d.exec),h))
    (slot : d.slots i = some code)
    (hit : RegExpUnit.expose (RegExpExec.run d.ops.exec h i s) = some (.normal (.object j),t)) :
    single d i s h = some (j,t) := by
  have exactCall := RegExpCore.dynamic (ops := d.native) (slots := d.slots)
    (fn := d.exec) (s := s) (RegExpExec.read_iff.mp read) slot
  have valid : RegExpCore.run d.native code h i s = some (.normal (some j),t) := by
    refine exactCall.symm.trans ?_
    change RegExpExec.run d.ops.exec h i s = _
    rw [← RegExpUnit.accept_exposed (RegExpExec.run d.ops.exec h i s),hit]
    rfl
  rw [single,read]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [ite_eq_left rfl,slot]
  dsimp only [Option.bind_some]
  rw [valid]
  rfl

theorem branch_path {d : Driver S} {h i s f code j t}
    (read : RegExpExec.get d.ops.exec h i RegExpExec.execKey = some (.normal (.object d.exec),h))
    (slot : d.slots i = some code)
    (hit : choose d.ops i s f h = some (.normal (.object j),t)) :
    branch d i s f h = some (j,t) := by
  rw [branch]
  by_cases global : (request i s f).global = true
  · rw [ite_eq_left global,hit]
    rfl
  rw [ite_eq_right global]
  dsimp only [choose] at hit
  rw [ite_eq_right global] at hit
  exact single_path read slot hit

theorem intrinsic {c p h j t} (ready : Native c p.source.flags h)
    (ran : Runs machine (invoke c p) h (.normal (.object j)) t) :
    RegExpArrayResult.run (driver c p.source.flags) h c.id (input p) = some (j,t) := by
  obtain ⟨⟨f,flags⟩,read⟩ := ready
  let d := driver c p.source.flags
  have asText (s : Text) :
      Objects.Strings.toText d.ops.exec.strings h (.primitive (.text s)) =
        if Objects.Strings.allowed s then some (.normal s,h) else none := by
    change (if Objects.Strings.allowed s then some (Objects.Completion.normal s) else none).map
      (fun r => (r,h)) = _
    cases Objects.Strings.allowed s <;> rfl
  have yes := Objects.RegExpMatches.run_iff.mpr (invoked.mp ran)
  change Objects.RegExpMatches.run d.ops h (.object c.id) (input p) = _ at yes
  change RegExpArrayResult.run d h c.id (input p) = _
  change RegExpFlags.access d.ops.exec.getter d.flagsGetter d.ops.exec.fuel h c.id
    Strings.Protocol.flags = _ at flags
  rw [Objects.RegExpMatches.run,input,asText] at yes
  rw [RegExpArrayResult.run,input,asText]
  cases ok : Objects.Strings.allowed p.subject
  · rw [ok] at yes; cases yes
  rw [ok] at yes
  change Objects.RegExpMatches.flags d.ops c.id p.subject h = _ at yes
  rw [Objects.RegExpMatches.flags] at yes
  erw [flags] at yes
  dsimp only [Outcome.after,Outcome.bind,Option.bind_eq_bind,Option.bind_some] at yes
  rw [asText] at yes
  rw [ite_eq_left rfl]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [flags]
  dsimp only [Option.bind_some]
  rw [asText]
  cases good : Objects.Strings.allowed f
  · rw [good] at yes; cases yes
  rw [good] at yes
  exact branch_path (d := d) (s := p.subject) (f := f) read c.branded yes

end JsProof.Test262.RegExpItems.ItemFlow

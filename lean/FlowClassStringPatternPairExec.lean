import FlowClassStringPatternPairRequest
import FlowClassRegExpMember

/-! Build the independently expected match using the intrinsic
    constructor and exec lookup. The same concrete expression checks
    the global binding before its argument, the prototype afterwards. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternPair.PairFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open Flow.NormalResult (require require_iff)
open StringScripts (World operations)
open StringScripts.StringFlow (Code V basic basic_effect body body_effect operand operand_effect)
open StringPattern (initial)
open StringPattern.PatternFlow (receiver receiver_iff convert convert_iff)
open RegExpMatch.AccessFlow (path path_effect resolves check_effect checked)
open Values (Text Datum)

open RegExpProtocol (Instance)
open StringPattern.PatternFlow (sourceOf source_iff source_exact parseText parse_iff parsed_iff
  allocate allocate_iff)
open RegExpCursor.CursorFlow (member member_iff member_effect)

def construct (d : Datum) : Code Instance :=
  (RegExpMatch.AccessFlow.check prototype).bind fun _ =>
    (sourceOf d).bind fun s => (parseText s).bind allocate

theorem construct_iff {h d r u} :
    Flow.Runs machine (construct d) h r u ↔ Built h d r u := by
  rw [construct,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,head,rest⟩
    obtain ⟨read,rfl⟩ := (check_effect ..).run.mp head
    obtain ⟨s,t,text,tail⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨pat,_,parsed,made⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨code,rfl⟩ := parse_iff.mp parsed
    exact ⟨checked.mp read,s,_,pat,source_iff.mp text,code,allocate_iff.mp made⟩
  rintro ⟨read,s,t,pat,text,code,made⟩
  exact ⟨(),h,(check_effect ..).run.mpr ⟨checked.mpr read,rfl⟩,
    .bind (source_iff.mpr text) (.bind (parse_iff.mpr ⟨code,rfl⟩) (allocate_iff.mpr made))⟩

theorem construct_exact {h d r u} :
    Flow.Runs machine (construct d) h r u ↔ build h d = some (r,u) := by
  rw [construct_iff]
  refine ⟨?_,built⟩
  rintro ⟨read,s,t,pat,text,code,made⟩
  rw [build,resolve,checked.mpr read]
  rw [source_exact.mpr text]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [parsed_iff.mpr code]
  dsimp only [Option.bind_some]
  rw [made.ran]
  rfl

def checkedCall (r : Instance) (s : Text) : Code ObjectId :=
  asObject (require (member r.context .exec (.done (.primitive (.text s)))))

theorem checkedCall_iff {r s h i t} :
    Flow.Runs machine (checkedCall r s) h i t ↔ RegExpCursor.Invoked r.context .exec h
      (RegExpCursor.argument s) (.normal (.object i),t) := by
  rw [checkedCall,asObject_iff,require_iff]
  exact member_iff (fun _ => rfl)

theorem checkedCall_exact {r s h i t} :
    Flow.Runs machine (checkedCall r s) h i t ↔ RegExpCursor.invoke r.context .exec h
      (RegExpCursor.argument s) = some (.normal (.object i),t) := by
  rw [checkedCall,asObject_iff,require_iff,Flow.Linear.runs_iff,
      member_effect (eval := RegExpCursor.argument s) (fun _ => rfl)]

def right (site : Site) (a : Argument) (s : Text) : Code ObjectId :=
  (RegExpMatch.AccessFlow.check binding).bind fun _ =>
    (argument site a).bind fun d =>
      (construct d).bind fun r => checkedCall r s

theorem right_iff {h a s i t} :
    (∃ site,Flow.Runs machine (right site a s) h i t) ↔ Executed h a s i t := by
  constructor
  · rintro ⟨site,run⟩
    obtain ⟨_,_,head,rest⟩ := Flow.Runs.bind_iff.mp run
    obtain ⟨read,rfl⟩ := (check_effect ..).run.mp head
    obtain ⟨d,b,arg,tail⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨r,u,built,exec⟩ := Flow.Runs.bind_iff.mp tail
    exact ⟨checked.mp read,d,b,r,u,arguments.mp ⟨site,arg⟩,
      construct_iff.mp built,checkedCall_iff.mp exec⟩
  rintro ⟨read,d,b,r,u,arg,made,exec⟩
  obtain ⟨site,ran⟩ := arguments.mpr arg
  exact ⟨site,.bind ((check_effect ..).run.mpr ⟨checked.mpr read,rfl⟩)
    (.bind ran (.bind (construct_iff.mpr made) (checkedCall_iff.mpr exec)))⟩

theorem right_exact {h a s i t} :
    Flow.Runs machine (right .allocate a s) h i t ↔ executed h a s = some (i,t) := by
  rw [right,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,head,rest⟩
    obtain ⟨read,rfl⟩ := (check_effect ..).run.mp head
    obtain ⟨d,b,arg,tail⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨r,u,made,exec⟩ := Flow.Runs.bind_iff.mp tail
    rw [executed,resolve,read,actual.mp arg]
    dsimp only
    rw [construct_exact.mp made]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [checkedCall_exact.mp exec]
    rfl
  intro hit
  obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨⟨r,u⟩,made,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨c,z⟩,ran,done⟩ := Assign.bind_some_iff.mp rest
  cases c with
  | normal x =>
    cases x <;> cases done
    exact ⟨(),h,(check_effect ..).run.mpr ⟨GeneratorMeta.guarded read,rfl⟩,
      .bind (actual.mpr rfl) (.bind (construct_exact.mpr made) (checkedCall_exact.mpr ran))⟩
  | _ => cases done

end JsProof.Test262.StringPatternPair.PairFlow

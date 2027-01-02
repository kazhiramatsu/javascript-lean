import FlowClassStringPatternExpected

/-! Match first. Read the requested result property, then the reference
    value, on the heap returned by the match. Each loop guard reads
    length anew, including the terminating guard. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPatternValues.ValueFlow
open Objects
open Flow.Linear (machine fetch effect sequence insist expectTrue Confirms)
open Values (Text Datum)
open StringScripts (World)
open StringScripts.StringFlow (V Code)
open StringPattern (Pattern)
open StringPattern.PatternFlow (call_exact request request_iff)
open RegExpMatch.AccessFlow (load load_effect reads)
open RegExpArray (guardAt)

def matched (f : Frame) (p : Pattern) : Code ObjectId :=
  (request .matching f.caller p).bind fun
  | .object i => .done i
  | _ => .blocked "expected a match array"

theorem matched_iff {f p h i t} :
    Flow.Runs machine (matched f p) h i t ↔
      StringPattern.Called .matching f.caller h p (.object i) t := by
  rw [matched,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨(_|j|_),u,called,result⟩ <;> cases result
    exact request_iff.mp called
  exact fun call => ⟨.object i,t,request_iff.mpr call,.done⟩

def row (f : Frame) (i : Nat) (r : Row) : Code Unit :=
  (matched f r.regexp).bind fun a =>
    (load a (r.field.key i)).bind fun x =>
      (expectation f i r.want).bind fun y =>
        expectTrue (ArraySearch.equal .indexOf x y)

theorem row_iff {f i r h t} :
    Flow.Runs machine (row f i r) h () t ↔ Compared f i h r t := by
  rw [row,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨a,u,first,next⟩
    obtain ⟨x,v,get,rest⟩ := Flow.Runs.bind_iff.mp next
    obtain ⟨xread,rfl⟩ := load_iff.mp get
    obtain ⟨y,z,want,test⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨yread,rfl⟩ := expected_iff.mp want
    obtain ⟨eq,rfl⟩ := (Confirms.test ..).run.mp test
    exact ⟨a,x,y,matched_iff.mp first,xread,yread,eq⟩
  rintro ⟨a,x,y,first,get,want,test⟩
  exact ⟨a,t,matched_iff.mpr first,.bind (load_iff.mpr ⟨get,rfl⟩)
    (.bind (expected_iff.mpr ⟨want,rfl⟩) ((Confirms.test ..).run.mpr ⟨test,rfl⟩))⟩

theorem compare_exact {f i h r t} : compare f i h r = some t ↔ Compared f i h r t := by
  refine ⟨compared,?_⟩
  rintro ⟨a,x,y,first,get,want,test⟩
  rw [compare,call_exact.mpr first]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [read_exact.mpr get]
  dsimp only [Option.bind_some]
  rw [expected_exact.mpr want]
  dsimp only [Option.bind_some]
  rw [test]
  rfl

def lengthCheck (a : Table) : Code Unit :=
  RegExpMatch.AccessFlow.check
    ⟨a.id,Assign.lengthKey,.primitive (.number (.ofNat a.size))⟩

theorem length_iff {a h t} :
    Flow.Runs machine (lengthCheck a) h () t ↔ LengthRead a h ∧ t = h := by
  rw [lengthCheck,(RegExpMatch.AccessFlow.check_effect ..).run,RegExpMatch.AccessFlow.checked]
  rfl

end JsProof.Test262.StringPatternValues.ValueFlow

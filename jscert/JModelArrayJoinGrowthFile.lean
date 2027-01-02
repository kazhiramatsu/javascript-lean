import JModelArrayJoinTrials
import JModelPipeline

/-!
Both constructor loops execute in order in a single VM with one
fresh pair of stores per occurrence. Duplicate constructors still
consume distinct visits. No expectation is shared between the two
programs merely because the constructor lists coincide.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.BorrowedJoin
open Objects Test262
open TypedArrays (Element)
open TypedJoinGrowth (Case)
open DataViewFlow (Trace)
open TypedArrayVisits (visit)
open ForOf.Resize (constructors)
variable {p : ArrayJoinGrowth.Program} {le : Bool} {xs : List Element}
  {c d : Case}

def loops (p : ArrayJoinGrowth.Program) (le : Bool) (xs : List Element) :=
  (visit (callback p.fixed le) xs).bind fun a =>
    (visit (callback p.tracking le) xs).bind fun b => .done (a,b)

theorem loops_iff {first second : List Element} :
    Trace (loops p le xs) () (first,second) () ↔
      Trace (visit (callback p.fixed le) xs) () first () ∧
      Trace (visit (callback p.tracking le) xs) () second () := by
  rw [loops,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff,Trace,Flow.VM.execution_iff,
    Trace,Flow.VM.execution_iff]
  constructor
  · rintro ⟨x,⟨⟩,a,b⟩
    obtain ⟨y,⟨⟩,run,last⟩ := Flow.Runs.bind_iff.mp b
    cases last
    exact ⟨a,run⟩
  · exact fun ⟨a,b⟩ => ⟨_,(),a,Flow.Runs.bind_iff.mpr ⟨_,(),b,.done⟩⟩

def Checked (p : ArrayJoinGrowth.Program) :=
  ∀ le enabled, let xs := constructors enabled
    Trace (loops p le xs) () (xs,xs) () ∧
      ∀ e ∈ xs, Trial p.fixed e le ∧ Trial p.tracking e le

theorem paired (ok : Checked p) (le enabled : Bool) :
    Visit p.fixed le (constructors enabled) ∧ Visit p.tracking le (constructors enabled) := by
  obtain ⟨both,all⟩ := ok le enabled
  obtain ⟨x,y⟩ := loops_iff.mp both
  exact ⟨⟨x,fun e j => (all e j).1⟩,y,fun e j => (all e j).2⟩

theorem checked_iff : Checked p ↔ ArrayJoinGrowth.Passed p := by
  constructor
  · intro ok
    exact ⟨fun le enabled => visit_iff.mp (paired ok le enabled).1,
      fun le enabled => visit_iff.mp (paired ok le enabled).2⟩
  · rintro ⟨a,b⟩ le enabled
    obtain ⟨left,one⟩ := visit_iff.mpr (a le enabled)
    obtain ⟨right,two⟩ := visit_iff.mpr (b le enabled)
    exact ⟨loops_iff.mpr ⟨left,right⟩,fun e j => ⟨one e j,two e j⟩⟩

theorem cut (run : Visit c le xs) {pre post : List Element} {e : Element}
    (eq : xs = pre ++ e :: post) :
    Visit c le pre ∧ Trial c e le ∧ Trace (callback c le e) () () () ∧ Visit c le post := by
  subst xs
  let ok := run.2
  have prior : ∀ i ∈ pre, Trial c i le := fun i seen => ok i (List.mem_append_left _ seen)
  have focus : Trial c e le := ok e (List.mem_append_right _ (.head _))
  have tail : ∀ i ∈ post, Trial c i le := fun i seen => ok i
    (List.mem_append_right _ (.tail _ seen))
  exact ⟨⟨TypedArrayVisits.visit_iff.mpr ⟨rfl,fun i j => (prior i j).executes⟩,prior⟩,
    focus,focus.executes,TypedArrayVisits.visit_iff.mpr ⟨rfl,fun i j => (tail i j).executes⟩,tail⟩

def spelling (c : Case) :=
  ArrayJoin.render c.separator 0 [] (pieces (live c) 0 c.shape.size)

theorem answers (ok : Checked p) :
    p.fixed.expected = spelling p.fixed ∧ p.tracking.expected = spelling p.tracking := by
  obtain ⟨left,right⟩ := (ok false false).2 .uint8 (.head _)
  exact ⟨left.result,right.result⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {mode : Bool} {src : String} :
    ArrayJoinGrowth.Pass mode src ↔
      Accepted sys s ArrayJoinGrowth.lexAll ArrayJoinGrowth.parse mode src Checked := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl
    (and_congr Iff.rfl checked_iff.symm)

end JsProof.JSCert.Registered.BorrowedJoin

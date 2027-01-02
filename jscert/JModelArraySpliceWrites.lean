import JModelArrayCapture
import JModelArraySpliceTrap

/-!
The public witnesses distinguish the return object, possibly a proxy,
from the source being modified. The splice script is split into copy,
target length assignment, source edits and source length assignment.
All phases share their actual intermediate heaps.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SpliceWrites
open Test262 Test262.ArraySpliceWrites
open GeneratorMeta (key num)
open IteratorCells (Memory)
open IteratorCells.Id (source arrayProto)
open Objects.Assign (lengthKey indexKey)
open Objects.ArrayCallback (indexValue)
open Objects.ArrayEdit (placements)
open ArrayActions (Change Capture)
variable {h t : Memory} {args : List Objects.Value} {i : Nat}

def Executed (h : Memory) (args : List Objects.Value) (i : Nat) (t : Memory) :=
  Objects.Get IteratorCells.invoke h source (key "splice") (.object source)
    h.nodes.length (.normal (.object spliceId),h) ∧
  t.extra.bad = false ∧ ∃ n,
    UpdateTrace.Exact edit h (ArrayActions.cut .splice source args) (.normal (.object i),t) n

theorem executed_iff : Executed h args i t ↔ Spliced h args i t := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨_,exactRun⟩
    obtain ⟨p,target,prep,rfl,path,_⟩ := ArrayActions.splice_iff.mp
      (ArrayActions.normal_iff.mpr (UpdateTrace.exact_iff.mp exactRun))
    obtain ⟨n,x,y,measured,first,resized,len,start,size,made,plan,small⟩ := prep
    exact ⟨n,x,y,measured,first,resized,target,p,len,start,size,
      Objects.ArraySpecies.create_iff.mp made,plan,small,
      UpdateTrace.walk_iff.mp (ArrayActions.edit_iff.mpr path)⟩
  · rintro ⟨n,x,y,measured,first,resized,target,p,len,start,size,made,plan,small,steps⟩
    have id : p.target = i := congrArg Objects.ArrayEdit.Plan.target plan
    rw [← id] at made plan
    refine ⟨p.script.length,UpdateTrace.exact_iff.mpr (ArrayActions.normal_iff.mp
      (ArrayActions.splice_iff.mpr ⟨p,target,?_,id,?_,rfl⟩))⟩
    · exact ⟨n,x,y,measured,first,resized,len,start,size,Objects.ArraySpecies.create_iff.mpr made,plan,small⟩
    · exact ArrayActions.edit_iff.mp (UpdateTrace.walk_iff.mpr steps)

def Phases (h : Memory) (args : List Objects.Value) (i : Nat) (t : Memory) :=
  ∃ p original a b c, Capture edit h .splice source args p original ∧
    p.target = i ∧ p.source = source ∧ p.method = .splice ∧
    Series.Path (Change edit) original p.copies a ∧
    Objects.Arrays.Forward.set branded api a i lengthKey (indexValue p.count) = some (.normal (),b) ∧
    (i = outer → SpliceTrap.Write a lengthKey (indexValue p.count) b) ∧
    Series.Path (Change edit) b (p.moves ++ p.deletions ++ placements source p.start p.items) c ∧
    Objects.Arrays.Forward.set branded api c source lengthKey (indexValue p.finalLength) =
      some (.normal (),t)

theorem phases (ok : Executed h args i t) : Phases h args i t := by
  obtain ⟨_,exactRun⟩ := ok.2.2
  obtain ⟨p,target,prep,id,path,_⟩ := ArrayActions.splice_iff.mp
    (ArrayActions.normal_iff.mpr (UpdateTrace.exact_iff.mp exactRun))
  have kind : p.source = source ∧ p.method = .splice := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,shape,_⟩ := prep
    exact ⟨congrArg Objects.ArrayEdit.Plan.source shape,congrArg Objects.ArrayEdit.Plan.method shape⟩
  rw [Objects.ArrayEdit.splice_schedule p kind.2,id,kind.1] at path
  obtain ⟨a,copies,afterCopies⟩ := Series.split.mp path
  obtain ⟨b,resize,afterTarget⟩ := Series.cons.mp afterCopies
  obtain ⟨c,edits,last⟩ := Series.split.mp afterTarget
  obtain ⟨z,assign,done⟩ := Series.cons.mp last
  cases Series.empty.mp done
  refine ⟨p,target,a,b,c,prep,id,kind.1,kind.2,copies,ArrayActions.change_iff.mp resize,
    ?_,edits,ArrayActions.change_iff.mp assign⟩
  intro proxy
  rw [proxy] at resize
  exact SpliceTrap.written (ArrayActions.change_iff.mp resize)

def Seen (helper : Bool) : ArraySpliceWrites.Program → Prop
  | .ordinary p => helper = false ∧ ∃ h i t b,
      Objects.Arrays.Forward.set branded Objects.Proxies.inert p.before arrayProto (indexKey 0)
        (.primitive (.text p.inherited)) = some (.normal (),h) ∧
      Executed h p.args i t ∧ Phases h p.args i t ∧ p.Flags t i b
  | .trapped p => helper = true ∧ ∃ h t,
      p.start = some h ∧ Executed h [num 0] outer t ∧ Phases h [num 0] outer t ∧ p.Compared t

theorem complete {Q : Prop} :
    Executed h args i t ∧ Phases h args i t ∧ Q ↔ Spliced h args i t ∧ Q := by
  constructor
  · exact fun ⟨run,_,after⟩ => ⟨executed_iff.mp run,after⟩
  · exact fun ⟨ok,after⟩ => ⟨executed_iff.mpr ok,phases (executed_iff.mpr ok),after⟩

theorem seen_iff {p helper} : Seen helper p ↔ Passed helper p := by
  cases p with
  | ordinary =>
    exact and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
      exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => complete
  | trapped =>
    exact and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr_right fun _ => complete

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {helper mode : Bool} {src : String} :
    Pass helper mode src ↔ Accepted sys s lexAll parse mode src (Seen helper) :=
  Series.file fun _ => seen_iff.symm

end JsProof.JSCert.Registered.SpliceWrites

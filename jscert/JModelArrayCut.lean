import JModelArrayCapture
import Test262ArrayCut

/-!
A large slice throws during preparation, before any property edit.
An insertion can leave the newly written element visible on failure.
With no splice arguments the two writes resize the species result and
the source in that order, using the length read before allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CutOrder
open Test262 Test262.ArrayCut
open GeneratorMeta (num)
open IteratorCells (Memory)
open IteratorCells.Id (source)
open ArrayPrepare (freshError exception rangeProto)
open Objects.Assign (indexKey lengthKey)
open Objects.ArraySearch (toLength)
open ArrayActions (Normal Change)
variable {h t : Memory} {c : ArrayCut.Trace}

theorem zero_throw {S : Type} {e : Objects.ArrayEdit.Ops S} {h t : Objects.Heap S} {r v} :
    UpdateTrace.Prepared e h r (.throwValue v) t ↔
      Objects.ArrayUpdate.Executes e h r (.throwValue v,t) 0 := by
  constructor
  · exact fun step => .thrown (UpdateTrace.prepared_iff.mp step)
  · intro hit
    generalize size : 0 = n at hit
    generalize eq : (Objects.Completion.throwValue v,t) = out at hit
    cases hit with
    | typeError => cases eq
    | thrown step => cases eq; exact UpdateTrace.prepared_iff.mpr step
    | @ready u p tr _ walk =>
      rw [List.eq_nil_of_length_eq_zero size.symm] at walk
      cases walk; cases eq

def Large (s : ArrayCut.Slice) (t : Memory) :=
  s.Built t ∧
  UpdateTrace.Prepared (ops ArrayCopy.inactive) t s.request (.throwValue (exception rangeProto t).1) (overflow t).2 ∧
  freshError (overflow t).2 (exception rangeProto t).1 rangeProto = true

theorem large_iff {s} : Large s t ↔ s.Rejected t :=
  and_congr_right fun _ => and_congr zero_throw Iff.rfl

def Inserted (a : ArrayCut.Insert) (u : Memory) :=
  Objects.Get IteratorCells.invoke firstHeap source spliceKey (.object source) firstHeap.nodes.length
    (.normal (.object spliceId),firstHeap) ∧
  ArrayActions.Rejected (ops first) firstHeap (request a.args) 3 u ∧
  Objects.Get IteratorCells.invoke u source (indexKey 0) (.object source) u.nodes.length
    (.normal (.primitive a.value),u) ∧ u.extra.bad = false

theorem inserted_iff {a} : Inserted a t ↔ a.Failed t :=
  and_congr_right fun _ => and_congr ArrayActions.rejected_iff Iff.rfl

def Recorded (c : ArrayCut.Trace) (u : Memory) :=
  ArrayEdge.resolved c.start "splice" spliceId = true ∧
  (∃ g n h i t s, Increased c.start g getsKey ∧
    (ops c.calls).base.convert g (.primitive c.size) = some (.normal n,h) ∧
    Objects.ArraySpecies.Creates species h source 0 (.normal i,t) ∧
    (ops c.calls).put t i lengthKey (num 0) = some (.normal (),s) ∧
    Stored s u (num (toLength n)) ∧
    Normal (ops c.calls) c.start (request []) 2 (.object i) u) ∧
  u.extra.bad = false ∧ Observed u getsKey c.wantGet ∧ Observed u setsKey c.wantSet ∧
    Observed u capture c.wantValue

theorem recorded_iff : Recorded c t ↔ c.Done t :=
  and_congr_right fun _ => and_congr (exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ArrayActions.normal_iff) Iff.rfl

theorem resize (ok : Recorded c t) :
    ∃ g n h i target middle,
      (ops c.calls).base.get c.start source lengthKey = some (.normal (.primitive c.size),g) ∧
      Increased c.start g getsKey ∧
      (ops c.calls).base.convert g (.primitive c.size) = some (.normal n,h) ∧
      Objects.ArraySpecies.Creates species h source 0 (.normal i,target) ∧
      Change (ops c.calls) target (.resize i 0) middle ∧
      Change (ops c.calls) middle (.resize source (toLength n)) t ∧
      UpdateTrace.Exact (ops c.calls) c.start (request []) (.normal (.object i),t) 2 := by
  obtain ⟨_,_,_,i,_,_,_,_,_,_,_,normal⟩ := ok.2.1
  obtain ⟨p,target,prep,rfl,path,_⟩ := ArrayActions.splice_iff.mp normal
  obtain ⟨n,x,y,h,v,w,measure,start,second,allocated,shape,_⟩ := prep
  have one : some (Objects.Completion.normal (.natural 0),h) =
      some (Objects.Completion.normal x,v) := start
  cases one
  have two : some (Objects.Completion.normal (.natural 0),h) =
      some (Objects.Completion.normal y,w) := second
  cases two
  have count : p.count = 0 := congrArg Objects.ArrayEdit.Plan.count shape
  rw [count] at allocated
  have plan : p = ArrayCut.script p.target (toLength n) [] := by
    change p = Objects.ArrayEdit.Plan.mk .splice source p.target (toLength n) (min (toLength n) 0)
      0 [] at shape
    rw [Nat.min_eq_right (Nat.zero_le _)] at shape
    exact shape
  rw [plan,empty_script] at path
  obtain ⟨middle,resizeFirst,tail⟩ := Series.cons.mp path
  obtain ⟨endState,resizeLast,done⟩ := Series.cons.mp tail
  cases Series.empty.mp done
  obtain ⟨⟨status,g⟩,read,convert⟩ := Objects.Assign.bind_some_iff.mp measure
  cases status with
  | normal =>
    obtain ⟨rfl,counter⟩ := obtained (c := c) read
    exact ⟨g,n,h,p.target,target,middle,read,counter,convert,Objects.ArraySpecies.create_iff.mp allocated,
      resizeFirst,resizeLast,UpdateTrace.exact_iff.mpr (ArrayActions.normal_iff.mp normal)⟩
  | _ => cases convert

def Seen : ArrayCut.Program → Prop
  | .large s => ∃ t, Large s t
  | .insert c => ∃ t, Inserted c t
  | .trace c => ∃ t, Recorded c t

theorem seen_iff {p} : Seen p ↔ Passed p := by
  cases p with
  | large => exact exists_congr fun _ => large_iff
  | insert => exact exists_congr fun _ => inserted_iff
  | trace => exact exists_congr fun _ => recorded_iff

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {mode : Bool} {src : String} :
    Pass mode src ↔ Accepted sys s lexAll parse mode src Seen :=
  Series.file fun _ => seen_iff.symm

end JsProof.JSCert.Registered.CutOrder

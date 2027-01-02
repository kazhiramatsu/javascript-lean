import JModelArraySortCore
import Test262ArraySortInvalid

/-!
For each invalid argument the comparator gate rejects before touching
the receiver. The undefined-comparator control reaches the throwing
length getter. The vector loop includes both attempts per element,
the Number increment and the terminal false comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SortInvalid
open Test262 Test262.ArraySortInvalid
open GeneratorMeta (num)
open IteratorCells (Memory)
open IteratorCells.Id (control)
open Objects.Assign (lengthKey indexKey)
open ArrayPrepare (freshError exception)
variable {p : ArraySortInvalid.Program} {c : Trial}

def Try (p : ArraySortInvalid.Program) (h : Memory) (c : Trial) (t : Memory) :=
  t = h ∧ Objects.ArraySort.Gate.Rejected ops h c.arg.value ∧
  SortPhases.Prepared ops h ⟨p.body.method,receiver c.borrowed,c.arg.value⟩ .typeError t ∧
  ∀ cap out, RangeWalk.Sorting ops h ⟨p.body.method,receiver c.borrowed,c.arg.value⟩ cap out ↔
    out = (.typeError,t)

theorem try_iff {t} : Try p p.initial c t ↔ t = p.initial ∧ p.Failed c.borrowed c.arg := by
  constructor
  · rintro ⟨rfl,rejected,prep,all⟩
    exact ⟨rfl,rejected,SortPhases.prepared_iff.mp prep,
      SortPhases.no_work.mp ((all 0 _).mpr rfl)⟩
  · rintro ⟨rfl,rejected,prep,exec⟩
    refine ⟨rfl,rejected,SortPhases.prepared_iff.mpr prep,?_⟩
    intro cap out
    rw [RangeWalk.sort_iff]
    constructor
    · exact fun ⟨_,hit,_⟩ => (Objects.ArraySort.Gate.independent rejected hit).1
    · rintro rfl
      exact ⟨0,exec,Nat.zero_le _⟩

theorem trials_iff {xs} : Series.Path (Try p) p.initial xs p.initial ↔ Trials p xs := by
  induction xs with
  | nil =>
    exact ⟨fun _ => .endOf,fun _ => Series.empty.mpr rfl⟩
  | cons c xs ih =>
    rw [Series.cons]
    constructor
    · rintro ⟨_,step,tail⟩
      obtain ⟨rfl,hit⟩ := try_iff.mp step
      exact .more hit (ih.mp tail)
    · intro hit
      cases hit with
      | more head tail => exact ⟨_,try_iff.mpr ⟨rfl,head⟩,ih.mpr tail⟩

def Iteration (p : ArraySortInvalid.Program) (render direct indirect : Values.Text)
    (length i : Nat) (a : Arg) (j : Nat) :=
  Reads p.initial vectorId lengthKey (num length) ∧ test i length = true ∧
  Reads p.initial vectorId (indexKey i) a.value ∧
  (∃ s, Described render a s ∧ Series.Path (Try p) p.initial
    [⟨false,a,s ++ direct⟩,⟨true,a,s ++ indirect⟩] p.initial) ∧
  j = i+1 ∧ Compound.ArithmeticNumber.sum (.ofNat i) (.ofNat 1) = some (.ofNat j)

def LoopRun (p : ArraySortInvalid.Program) (render direct indirect : Values.Text)
    (length i : Nat) (xs : List Arg) :=
  ∃ j, Series.Path (Iteration p render direct indirect length) i xs j ∧
    Reads p.initial vectorId lengthKey (num length) ∧ test j length = false

theorem loop_iff {render direct indirect length i xs} :
    LoopRun p render direct indirect length i xs ↔ Loop p render direct indirect length i xs := by
  induction xs generalizing i with
  | nil =>
    constructor
    · rintro ⟨_,path,size,test⟩
      cases Series.empty.mp path
      exact .stop size test
    · intro run
      cases run with
      | stop read done => exact ⟨_,Series.empty.mpr rfl,read,done⟩
  | cons a xs ih =>
    constructor
    · rintro ⟨j,path,final⟩
      obtain ⟨_,⟨size,guard,read,⟨_,text,trials⟩,rfl,add⟩,more⟩ := Series.cons.mp path
      exact .step size guard read text (trials_iff.mp trials) add (ih.mp ⟨j,more,final⟩)
    · intro run
      cases run with
      | step size guard read text trials add more =>
        obtain ⟨j,tail,final⟩ := ih.mpr more
        exact ⟨j,Series.cons.mpr ⟨_,⟨size,guard,read,⟨_,text,trials_iff.mpr trials⟩,rfl,add⟩,tail⟩,final⟩

def Cases (p : ArraySortInvalid.Program) : Body → Prop
  | .fixed xs => xs.isEmpty = false ∧ Series.Path (Try p) p.initial xs p.initial
  | .each xs yes no => xs.isEmpty = false ∧ xs.length ≤ Objects.Arrays.maxLength ∧
      ∀ render, LoopRun p render yes no xs.length 0 xs

theorem cases_iff {body} : Cases p body ↔ p.Assertions body := by
  cases body with
  | fixed => exact and_congr_right fun _ => trials_iff
  | each => exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun _ => loop_iff

def Seen (p : ArraySortInvalid.Program) :=
  p.Links ∧ Cases p p.body ∧
  Objects.Get barrier p.initial control lengthKey (.object control) p.initial.nodes.length
    (ArrayCopy.raise ArrayCopy.testProto p.initial) ∧
  let ex := exception ArrayCopy.testProto p.initial
  SortPhases.Prepared ops p.initial ⟨p.body.method,.object control,.undef⟩ (.throwValue ex.1) ex.2 ∧
  RangeWalk.Sorting ops p.initial ⟨p.body.method,.object control,.undef⟩ 0 (.throwValue ex.1,ex.2) ∧
  freshError ex.2 ex.1 ArrayCopy.testProto = true

theorem seen_iff : Seen p ↔ Passed p := by
  constructor
  · rintro ⟨links,tests,read,_,run,final⟩
    exact ⟨links,cases_iff.mp tests,read,SortPhases.no_work.mp run,final⟩
  · rintro ⟨links,tests,read,run,final⟩
    exact ⟨links,cases_iff.mpr tests,read,SortPhases.prepared_iff.mpr (if_undefined p _).1,
      SortPhases.no_work.mpr run,final⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {mode : Bool} {src : String} :
    Pass mode src ↔ Accepted sys s lexAll parse mode src Seen :=
  Series.file fun _ => seen_iff.symm

end JsProof.JSCert.Registered.SortInvalid

import JModelArraySearchTrace
import Test262ArrayOffset

/-!
Relate length lookup, numeric coercion, optional start conversion and
indexed search on the actual receiver. A saved answer passes through
a write and a read on the global object before the next trial.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SearchOffset
open Test262 Test262.ArrayOffset SearchWalk
open IteratorCells (Memory)
open IteratorCells.Id (global)
open GeneratorMeta (flag)
variable {w : Size} {r : Receiver} {base : Objects.ObjectId} {h z : Memory} {q : Trial}

def Length (w : Size) (h : Memory) (request : Objects.ArraySearch.Request) :=
  ∃ query prepared i u raw a x b,
    Start w.ops h request (.normal query) prepared ∧
    Objects.ArraySearch.toObject w.ops h request.receiver = some (.normal i,u) ∧
    Objects.Get IteratorCells.invoke u i Objects.Assign.lengthKey (.object i)
      u.nodes.length (.normal raw,a) ∧
    Objects.Strings.Coerced w.numbers a raw .number w.numbers.codec.asNumber (.normal x,b) ∧
    Objects.ArraySearch.Started w.ops request i b
      (Objects.ArraySearch.toLength (Objects.ArraySearch.truncate x)) query prepared

theorem measured {request answer}
    (hit : Normal w.ops h request answer z) : Length w h request := by
  obtain ⟨_,_,query,t,_,_,_,prep,_⟩ := hit
  obtain ⟨i,u,raw,a,x,b,box,read,num,go⟩ := before_indices (w := w) (start_iff.mp prep)
  exact ⟨query,t,i,u,raw,a,x,b,prep,box,read,num,go⟩

def Try (w : Size) (r : Receiver) (base : Objects.ObjectId) (h : Memory) (q : Trial) (z : Memory) :=
  ∃ i u answer a seen, choose r base h q = some (i,u) ∧ available u r i q.method = true ∧
    Sparse w.ops u (q.request r i) answer a ∧ Length w u (q.request r i) ∧
    observe r a answer = some (seen,z) ∧
    (!z.extra.bad && Properties.same seen (.primitive q.want)) = true ∧
    ∀ aux, r = .saved aux →
      Objects.Set IteratorCells.invoke a global savedKey answer (.object global) a.nodes.length
        (.normal true,z) ∧ Objects.Get IteratorCells.invoke z global savedKey (.object global)
        z.nodes.length (.normal seen,z)

theorem trial_iff : Try w r base h q z ↔ Executed w r q base h z := by
  constructor
  · rintro ⟨i,u,v,a,y,select,read,hit,_,seen,check,_⟩
    obtain ⟨fast,normal⟩ := (sparse_iff w.plain).mp hit
    exact ⟨i,u,v,a,y,select,read,fast,normal,seen,check⟩
  · rintro ⟨i,u,v,a,y,select,read,fast,normal,seen,check⟩
    have hit := (sparse_iff w.plain).mpr ⟨fast,normal⟩
    refine ⟨i,u,v,a,y,select,read,hit,measured hit.2,seen,check,?_⟩
    rintro aux rfl
    exact saved_read seen

theorem steps {xs} : Sequence w r base h xs z ↔
    Series.Path (Try w r base) h xs z ∧ finish w z = true := by
  induction xs generalizing h with
  | nil =>
    rw [Series.empty]
    constructor
    · intro stop; cases stop with | done ok => exact ⟨rfl,ok⟩
    · exact fun ⟨rfl,ok⟩ => .done ok
  | cons x xs ih =>
    rw [Series.cons]
    constructor
    · intro run
      cases run with
      | step first rest =>
        obtain ⟨tail,ok⟩ := ih.mp rest
        exact ⟨⟨_,trial_iff.mpr first,tail⟩,ok⟩
    · rintro ⟨⟨_,first,rest⟩,ok⟩
      exact .step (trial_iff.mp first) (ih.mpr ⟨rest,ok⟩)

def Seen (p : ArrayOffset.Program) (z : Memory) :=
  ∃ i h, setup p.size p.receiver = some (i,h) ∧
    Series.Path (Try p.size p.receiver i) h p.trials z ∧ finish p.size z = true ∧
    ∀ marks, p.size = .marked marks →
      Objects.Get IteratorCells.invoke z global stringKey (.object global) z.nodes.length
        (.normal (flag true),z) ∧
      Objects.Get IteratorCells.invoke z global numericKey (.object global) z.nodes.length
        (.normal (flag true),z)

theorem seen_iff {p} : Seen p z ↔ Complete p z := by
  constructor
  · rintro ⟨i,h,start,run,ok,_⟩
    exact ⟨i,h,start,steps.mpr ⟨run,ok⟩⟩
  · rintro ⟨i,h,start,seq⟩
    obtain ⟨run,ok⟩ := steps.mp seq
    refine ⟨i,h,start,run,ok,?_⟩
    intro marks kind
    rw [kind] at seq
    exact flags_read seq

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {mode helper : Bool} {src : String} :
    Pass helper mode src ↔ Accepted sys s lexAll parse mode src
      (fun p => helper = false ∧ ∃ z, Seen p z) :=
  Series.file fun _ => and_congr_right fun _ => exists_congr fun _ => seen_iff.symm

end JsProof.JSCert.Registered.SearchOffset

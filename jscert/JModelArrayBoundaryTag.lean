import JModelArrayBoundaryExtend
import FlowClassOrdinaryTag

/-!
The extension changes the prototype object itself. Subsequent reads and
brand inspection therefore use its new heap. An indexed write cannot
introduce @@toStringTag or detach the root. The observed text and final
heap follow independently of the expected string in the script.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayBoundaryVM
open Objects Test262
open Test262.GeneratorMeta (V)
open Test262.ArrayBoundary (Mutation resulting tagger Reads)
open Test262.ArrayCoercion (arrayProto prototype Memory Book inert src intrinsicText)
open ArrayLengthVM (read_iff fire dispatched Run)
variable {p : Mutation} {o : Object} {h : Memory} {out : Outcome Book V}

def property (i : ObjectId) (k : Key) (v : V) : Flow.Linear.Code Memory (Objects.Completion V) :=
  .read fun h => Flow.OrdinaryAccess.get (fire inert) i k v h.nodes.length

theorem properties : Flow.OrdinaryTag.Reads Flow.Linear.machine tagger property := by
  intro i k v h r t
  rw [property,Flow.Runs.read_iff]
  exact Flow.OrdinaryAccess.get_iff (dispatched inert) i k v h.nodes.length

def Tag (h : Memory) (out : Outcome Book V) :=
  Run (Flow.OrdinaryTag.compile tagger property (.object arrayProto)) h out

theorem tag_iff :
    Tag h out ↔ Tagging.Describes tagger h (.object arrayProto) out := by
  have valid : Tagging.Ordered tagger h (.object arrayProto) := by
    intro i t boxed id obj dst handler found regular proxy
    cases proxy
  exact Flow.OrdinaryTag.described properties valid

theorem intrinsic (ok : Updated p o) :
    Tag (resulting o) (.normal (Tagging.surround (Tagging.ascii "Array")),resulting o) := by
  obtain ⟨proto,_,_,frame⟩ := layout ok
  have missing : o.own Tagging.tagKey = none :=
    frame _ (by intro nope; cases nope) (by intro nope; cases nope)
  have read : Objects.Get inert (resulting o) arrayProto Tagging.tagKey (.object arrayProto)
      (resulting o).nodes.length (.normal .undef,resulting o) :=
    ⟨_,.parent (o:=o) rfl missing proto (.missing (o:=prototype) rfl rfl rfl),.absent⟩
  apply tag_iff.mpr
  exact .read (isArray:=true) (i:=arrayProto) (t:=resulting o)
    (observed:=(.normal .undef,resulting o)) rfl (.array (o:=o) rfl rfl)
      (Objects.get_iff.mp read)

def Extended (p : Mutation) :=
  ∃ o, Updated p o ∧
    (∀ q ∈ p.checks, ArrayLengthVM.Read inert (resulting o) arrayProto q.1 (.object arrayProto)
      (resulting o).nodes.length (.normal (.primitive q.2),resulting o)) ∧
    ArrayLengthVM.Read inert (resulting o) src Conversion.toStringKey (.object src) (resulting o).nodes.length
      (.normal (.object intrinsicText),resulting o) ∧
    ∃ t, Tag (resulting o) (.normal (.primitive (.text p.tag)),t)

theorem extended_iff : Extended p ↔ p.Passed := by
  refine exists_congr fun o => and_congr updated_iff (and_congr ?_ ?_)
  · exact forall_congr' fun _ => forall_congr' fun _ => read_iff
  · exact and_congr read_iff (exists_congr fun _ => tag_iff)

theorem exact_tag (ran : Extended p) :
    p.tag = Tagging.ascii "[object Array]" ∧
    ∃ o, Updated p o ∧ Tag (resulting o) (.normal (.primitive (.text p.tag)),resulting o) := by
  obtain ⟨o,ok,_,_,t,seen⟩ := ran
  have eq := ArrayLengthVM.unique (show Run _ _ _ from seen)
    (show Run _ _ _ from intrinsic ok)
  obtain ⟨code,rfl⟩ := Prod.mk.inj eq
  have expected : p.tag = Tagging.ascii "[object Array]" :=
    Values.Datum.text.inj (Objects.Value.primitive.inj (Objects.Completion.normal.inj code))
  exact ⟨expected,o,ok,seen⟩

end JsProof.JSCert.Registered.ArrayBoundaryVM

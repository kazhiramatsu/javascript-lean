import JSourceCallPositionCall
import JSourceCallOrderLabels

/-!
Connect one-based VM invocation IDs to the corresponding static
occurrences. Declaration order is preorder. The activation sequence
may have a different order, including extra ignored arguments.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallPosition
open Typed CallTree CallReader
open Pipe (Package)

variable {source : String} {q child other : Code} {p : Package} {args : List Code}
  {i j a b : Nat} {k l : Token} {path alt : List Nat}

open CallOrder (pathFor atPath path_injective event_path path_event has_label)
open CallVisit (Event events Probe)
variable {doc : Document} {s t : Site} {x : Flow.Val} {n : Nat} {e : Event}

def byId (doc : Document) (id : Nat) : Option Site :=
  (pathFor doc.tree id).bind (locate doc)

def callAt (source : String) (id : Nat) : Option Site :=
  (index source).bind fun doc => byId doc id

theorem callAt_iff :
    callAt source i = some s ↔ ∃ doc path p args, Indexed source doc ∧
      pathFor doc.tree i = some path ∧ atPath doc.tree path = some (.call p args) ∧
      Located source doc (marks doc.tree path p args) s := by
  rw [callAt,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨doc,ok,hit⟩
    obtain ⟨path,item,loc⟩ := Option.bind_eq_some_iff.mp hit
    have h := index_iff.mp ok
    obtain ⟨p,args,term,placed⟩ := (locate_iff h).mp loc
    exact ⟨doc,path,p,args,h,item,term,placed⟩
  · rintro ⟨doc,path,p,args,h,item,term,placed⟩
    exact ⟨doc,index_iff.mpr h,Option.bind_eq_some_iff.mpr ⟨path,item,placed.result term⟩⟩

theorem callAt_bound (run : callAt source i = some s) :
    s.Ordered ∧ s.stop ≤ source.utf8ByteSize := by
  obtain ⟨_,_,_,_,h,_,term,placed⟩ := callAt_iff.mp run
  exact ⟨placed.order h (marks_exact term).order,placed.stop⟩

theorem callAt_distinct (first : callAt source i = some s) (second : callAt source j = some t)
    (different : i ≠ j) : s.opening ≠ t.opening ∧ s.keyword ≠ t.keyword := by
  obtain ⟨doc,path,_,_,ready,one,h,a⟩ := callAt_iff.mp first
  obtain ⟨other,alt,_,_,checked,two,g,b⟩ := callAt_iff.mp second
  cases Option.some.inj ((index_iff.mpr ready).symm.trans (index_iff.mpr checked))
  have ne : path ≠ alt := by
    rintro rfl
    exact different (path_injective one two)
  exact ⟨fun eq => ne (locate_injective ready (a.result h) (b.result g) eq),
    fun eq => ne (keyword_injective ready (a.result h) (b.result g) eq)⟩

theorem event_anchor (ok : CallReader.read source = some q)
    (seen : e ∈ events n 0 x q) :
    ∃ path args, pathFor q (e.number+1) = some path ∧
      atPath q path = some (.call e.record.source args) ∧ e.record.inputs = values x args ∧
      ∃ ts, Flow.Reader.lex source = .ok ts ∧ RawMark ts (start q path + 1) .function := by
  obtain ⟨path,args,item,term,vs⟩ := event_path seen
  obtain ⟨ts,lexed,_,name,_⟩ := raw_marks ok term
  exact ⟨path,args,item,term,vs,ts,lexed,name⟩

theorem Indexed.event (ready : Indexed source doc) (seen : e ∈ events n 0 x doc.tree) :
    ∃ path args s, pathFor doc.tree (e.number+1) = some path ∧
      atPath doc.tree path = some (.call e.record.source args) ∧ e.record.inputs = values x args ∧
      callAt source (e.number+1) = some s ∧
      Located source doc (marks doc.tree path e.record.source args) s := by
  obtain ⟨path,args,item,term,vs⟩ := event_path seen
  obtain ⟨s,_,placed⟩ := ready.exists_site term
  exact ⟨path,args,s,item,term,vs,callAt_iff.mpr ⟨doc,path,_,_,ready,item,term,placed⟩,placed⟩

theorem events_iff (ready : Indexed source doc) (n : Nat) (x : Flow.Val) (i : Nat) :
    (∃ s, callAt source i = some s) ↔ ∃ e ∈ events n 0 x doc.tree, e.number+1 = i := by
  constructor
  · rintro ⟨s,hit⟩
    obtain ⟨other,_,_,_,ok,point,_⟩ := callAt_iff.mp hit
    cases Option.some.inj ((index_iff.mpr ready).symm.trans (index_iff.mpr ok))
    exact path_event n x point
  · rintro ⟨e,seen,rfl⟩
    obtain ⟨_,_,s,_,_,_,hit,_⟩ := ready.event seen
    exact ⟨s,hit⟩

theorem after_compile {expr : E .t_expr} (compiled : CallReader.compile source = some expr)
    (run : callAt source i = some s) :
    ∃ doc, index source = some doc ∧ expression doc.tree = expr ∧
      ∀ n x, ∃ e ∈ events n 0 x doc.tree, e.number+1 = i := by
  obtain ⟨doc,_,_,_,ok,_⟩ := callAt_iff.mp run
  exact ⟨doc,index_iff.mpr ok,Option.some.inj (ok.compiled.symm.trans compiled),
    fun n x => (events_iff ok n x i).mp ⟨s,run⟩⟩

theorem zero_id (source : String) : callAt source 0 = none := by
  unfold callAt
  cases index source <;> rfl

end JsProof.JSCert.Source.CallPosition

#print axioms JsProof.JSCert.Source.CallPosition.callAt_iff
#print axioms JsProof.JSCert.Source.CallPosition.callAt_bound
#print axioms JsProof.JSCert.Source.CallPosition.callAt_distinct
#print axioms JsProof.JSCert.Source.CallPosition.event_anchor
#print axioms JsProof.JSCert.Source.CallPosition.Indexed.event
#print axioms JsProof.JSCert.Source.CallPosition.events_iff
#print axioms JsProof.JSCert.Source.CallPosition.after_compile
#print axioms JsProof.JSCert.Source.CallPosition.zero_id

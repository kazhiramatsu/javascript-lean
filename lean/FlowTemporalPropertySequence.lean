import FlowTemporalPropertyRead

/-!
A read followed by arbitrary helper invocations. In particular, the
destructive probe is performed on the same heap as the preceding read.
The tail may inspect any effects of deletion using a second invocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPropertyComposition
open Values Objects Properties
open TemporalMetadata (Observed)
open PropertyComposition (Invocation Code seq seq_iff expect_step)
open Flow.ObjectEffect (require lift normal inspect)
open Flow (Runs)

variable {S : Type} {sys : Flow.System (Heap S) Invocation Unit}
  {call : Calls S} {h t u : Heap S} {o : Object} {i fn : ObjectId}
  {r : Option TemporalMetadata.Read} {site : Site} {s : Statement}
  {table : Table} {tables : Statement → Table} {p : TemporalMetadata.Program}

def compile (call : Calls S) (s : Statement) (i : ObjectId)
    (r : Option TemporalMetadata.Read) (rest : List Invocation) : Code S :=
  seq (read call s i r) (PropertyComposition.compile rest)

def Trace (call : Calls S) (table : Table) (h : Heap S)
    (s : Statement) (i : ObjectId) (r : Option TemporalMetadata.Read)
    (rest : List Invocation) (t : Heap S) : Prop :=
  Flow.VM.Trace (PropertyComposition.expand call table)
    (Flow.VM.start (compile call s i r rest) h) (Flow.VM.start (.done ()) t)

theorem split_iff {rest : List Invocation} :
    Trace call table h s i r rest t ↔
      ∃ mid, Runs (Flow.plain (PropertyComposition.expand call table))
        (read call s i r) h () mid ∧ PropertyComposition.Evaluates call table mid rest t := by
  rw [Trace,Flow.VM.execution_iff,compile,seq_iff]
  exact exists_congr fun _ => and_congr_right fun _ => Flow.VM.execution_iff.symm

theorem append_iff {xs ys : List Invocation} :
    Trace call table h s i r (xs ++ ys) t ↔
      ∃ mid, Trace call table h s i r xs mid ∧ PropertyComposition.Evaluates call table mid ys t := by
  rw [split_iff]
  constructor
  · rintro ⟨_,before,all⟩
    obtain ⟨_,first,last⟩ := PropertyComposition.append_iff.mp all
    exact ⟨_,split_iff.mpr ⟨_,before,first⟩,last⟩
  · rintro ⟨_,first,last⟩
    obtain ⟨_,before,head⟩ := split_iff.mp first
    exact ⟨_,before,PropertyComposition.append_iff.mpr ⟨_,head,last⟩⟩

theorem trace_iff {rest : List Invocation} (node : h.node i = some o)
    (own : o.own s.key = some (site.descriptor fn)) :
    Trace call table h s i r rest t ↔
      Observed s site r ∧ PropertyComposition.Evaluates call table h rest t := by
  rw [split_iff]
  constructor
  · rintro ⟨_,before,after⟩
    obtain ⟨seen,rfl⟩ := (read_iff node own).mp before
    exact ⟨seen,after⟩
  · rintro ⟨seen,after⟩
    exact ⟨_,(read_iff node own).mpr ⟨seen,rfl⟩,after⟩

theorem single_iff (node : h.node i = some o)
    (own : o.own s.key = some (site.descriptor fn)) :
    Trace call table h s i r [⟨s,i,fn⟩] t ↔
      Observed s site r ∧ PropertyComposition.Issued call table h ⟨s,i,fn⟩ t :=
  (trace_iff node own).trans (and_congr_right fun _ => PropertyComposition.single_iff)

theorem frame (node : h.node i = some o)
    (own : o.own s.key = some (site.descriptor fn))
    (ran : Trace call table h s i r [⟨s,i,fn⟩] t) :
    t = h.setNode i (o.erase s.key) := by
  obtain ⟨_,hit,_,after⟩ := ((single_iff node own).mp ran).2.frame
  cases Option.some.inj (node.symm.trans hit)
  exact after

theorem unique {other : Calls S} (node : h.node i = some o)
    (own : o.own s.key = some (site.descriptor fn))
    (first : Trace call table h s i r [⟨s,i,fn⟩] t)
    (second : Trace other table h s i r [⟨s,i,fn⟩] u) : t = u :=
  (frame node own first).trans (frame node own second).symm

def Universal (table : Table) (s : Statement) (r : Option TemporalMetadata.Read) : Prop :=
  ∃ site, Properties.lookup table s = some site ∧
    ∀ (S : Type) (call : Calls S) (h : Heap S) (i fn : ObjectId) (o : Object),
      h.node i = some o → o.own s.key = some (site.descriptor fn) →
        Trace call table h s i r [⟨s,i,fn⟩] (h.setNode i (o.erase s.key))

theorem realized (ok : Universal table s r) (hit : Properties.lookup table s = some site)
    (call : Calls Unit) :
    let h := representative s site
    let obj : Object := { properties := [(s.key,site.descriptor 1)] }
    Trace call table h s 0 r [⟨s,0,1⟩] (h.setNode 0 (obj.erase s.key)) := by
  obtain ⟨_,got,run⟩ := ok
  cases Option.some.inj (got.symm.trans hit)
  exact run Unit call _ 0 1 _ rfl (Object.own_put ({} : Object) s.key (site.descriptor 1))

theorem universal_iff : Universal table s r ↔
    PropertyComposition.Universal table s ∧
    ∃ site, Properties.lookup table s = some site ∧ Observed s site r := by
  constructor
  · rintro ⟨site,hit,all⟩
    constructor
    · refine ⟨site,hit,?_⟩
      intro S call h i fn o node own
      exact ((trace_iff node own).mp (all S call h i fn o node own)).2
    · refine ⟨site,hit,?_⟩
      let obj : Object := { properties := [(s.key,site.descriptor 1)] }
      have node : (representative s site).node 0 = some obj := rfl
      have own : obj.own s.key = some (site.descriptor 1) :=
        Object.own_put ({} : Object) s.key (site.descriptor 1)
      exact ((trace_iff node own).mp
        (realized ⟨site,hit,all⟩ hit (fun _ _ _ u => (.typeError,u)))).1
  · rintro ⟨⟨site,hit,all⟩,_,got,seen⟩
    cases Option.some.inj (hit.symm.trans got)
    refine ⟨site,hit,?_⟩
    intro S call h i fn o node own
    exact (trace_iff node own).mpr ⟨seen,all S call h i fn o node own⟩

end JsProof.Test262.TemporalPropertyComposition

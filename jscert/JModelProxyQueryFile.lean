import JModelProxyQueryRows
import JModelProxyVisit
import JModelSeries
import Test262ProxyQuery

/-! A section resets the view at each top-level query. The comparison
executes all paired reads consecutively within one such view. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.QueryView
open Objects (Heap ObjectId Outcome Key)
open Objects.Proxies.Presence (keyValue)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff)
open Test262.ProxyForward (trapId handlerId targetId)
open Test262.ProxyQuery (Section Program Query Origin Memory Trap View Wanted realm view original)
open Test262.GeneratorMeta (num flag)
open ProxyTransit (V Code Fixed named)
variable {s : Section} {v : View} {h t : Memory} {k : Key} {a : V}
open Test262.ProxyQuery (Observed Passed)
open ProxyTransit (Visit named_fixed visits onGet onHas)

def Reading (s : Section) (v : View) (k : Key) (w : Wanted) :=
  Visit v.queries.links v.queries.readMethod (named "get")
    (ProxyTransit.get v.queries.accessors k v.self)
    (onGet v.queries (dispatch s) k v.self) 3 v.base v.h (w.value v) v.h

def Present (s : Section) (v : View) (k : Key) (b : Bool) :=
  Visit v.queries.links v.queries.hasMethod (named "has")
    (fun id => Flow.ProxyPresence.ordinary id k)
    (onHas v.queries (dispatch s) k) 3 v.base v.h b v.h

def Seen (s : Section) : Query → Prop
  | .read o k w => Reading s (view s o) k w
  | .has o k b => Present s (view s o) k b
  | .array => ∃ ns, s.target = .array ns ∧
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compare s ns) (realm s))
      (Flow.VM.start (.done ()) (realm s))

theorem seen (s : Section) (q : Query) : Seen s q ↔ Observed s q := by
  cases q with
  | read o k w =>
    have ok := origin s o
    exact (visits ok.get (named_fixed _)).trans (reads ok k w)
  | has o k b =>
    have ok := origin s o
    exact (visits ok.has (named_fixed _)).trans (present ok k b)
  | array =>
    rw [Seen,Observed]
    refine exists_congr fun ns => and_congr_right fun _ => ?_
    rw [Flow.VM.execution_iff,compared_all]
    exact ⟨fun a => ⟨a.1,a.2.1⟩,fun a => ⟨a.1,a.2,rfl⟩⟩

def Checked (arrays : Bool) (p : Test262.ProxyQuery.Program) :=
  Program.arrays p = arrays ∧ ∀ s ∈ p, ∀ q ∈ s.queries, Seen s q

theorem checked (arrays p) : Passed arrays p ↔ Checked arrays p :=
  ⟨fun h => ⟨h.1,fun s hs q hq => (seen s q).mpr (h.2 s hs q hq)⟩,
   fun h => ⟨h.1,fun s hs q hq => (seen s q).mp (h.2 s hs q hq)⟩⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {first : W}
    {src : String} {strict arrays : Bool} :
    Test262.ProxyQuery.Pass arrays strict src ↔ Accepted sys first Test262.ProxyQuery.lexAll
      Test262.ProxyQuery.parse strict src (Checked arrays) :=
  Series.file (checked arrays)

end JsProof.JSCert.Registered.QueryView

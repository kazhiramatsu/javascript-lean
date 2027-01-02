import JModelModuleStreamGraph
import JModelModuleStreamObserve

/-!
The four supplied files determine the three responses. Use the actual
script goal on the caller and Module on dependencies. The timing domain
is the loader and subscriber clocks of DynamicStreams, independently
chosen for the two consumers in the paired form.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.StreamFile
open Test262 Test262.DynamicStreams
open Flow (System Runs)
open Flow.Linear (machine)
open Modules (File)
variable {W Q R : Type} {sys : System W Q R} {s : W}
variable {root a b c : File} {p : DynamicStreams.Program} {strict : Bool} {f : Form}

def Evidence (sys : System W Q R) (s : W) (f : Form) (strict : Bool) (root a b c : File)
    (p : DynamicStreams.Program) :=
  Runs sys (GoalRead.readAs (Runtime.tokenize strict) (DynamicStreams.parse f) root.source) s p s ∧
    StreamGraph.Supplied sys s root.name a b c p.paths p.values ∧ StreamObserve.Profile p f

theorem evidence_iff : Evidence sys s f strict root a b c p ↔ Completed f strict root a b c p := by
  rw [Evidence,GoalRead.read_iff,and_iff_left rfl,StreamGraph.supplied_iff,
    StreamObserve.profile_iff]
  exact ⟨fun ⟨src,g,vm⟩ => ⟨src,g,vm⟩,fun h => ⟨h.source,h.graph,h.observations⟩⟩

def GraphObservation (sys : System W Q R) (s : W) (f : Form) (strict : Bool) (files : List File) : Prop :=
  ∃ root a b c p, files = [root,a,b,c] ∧ Evidence sys s f strict root a b c p

theorem file (sys : System W Q R) (s : W) (f : Form) (strict : Bool) (files : List File) :
    DynamicStreams.Pass f strict files ↔ GraphObservation sys s f strict files := by
  unfold GraphObservation
  constructor
  · rintro ⟨root,a,b,c,p,eq,h⟩; exact ⟨_,_,_,_,_,eq,evidence_iff.mpr h⟩
  · rintro ⟨root,a,b,c,p,eq,h⟩; exact ⟨_,_,_,_,_,eq,evidence_iff.mp h⟩

theorem origin (h : Evidence sys s f strict root a b c p) :
    (∃ ts, Runtime.Lex.Scanned true true (bytes root.source) ts ∧
      DynamicStreams.parse f ts = some p) ∧
    (∃ line ending, Runtime.Lex.Scanned false true (bytes c.source)
      [⟨.word "throw",line⟩,⟨.str p.values.reason,false⟩,⟨.semi,ending⟩]) :=
  ⟨decoded (evidence_iff.mp h).source,(evidence_iff.mp h).reason⟩

theorem array_closed (h : Evidence sys s .loop strict root a b c p) (early : Nat → Bool) :
    ∃ out, Runs machine (StreamLoop.iterate p.values early eager) [] out
      [p.values.first,p.values.second] ∧ out.remaining = [.first] ∧
      out.completion = .rejected p.values.error ∧ out.close = true ∧
      StreamLoop.Reported p early ⟨.promise 2,[[.scalar .undef]]⟩ := by
  have vm : StreamProduce.ArrayRun p := h.2.2
  exact ⟨_,(vm.2 early).1,rfl,rfl,rfl,(vm.2 early).2⟩

theorem pair (h : Evidence sys s .paired strict root a b c p) (a b : Schedule) :
    StreamWatch.Checked p.values .direct a p.values ∧
    StreamWatch.Checked p.values .explicit b p.values ∧
    client p a b = some ⟨.scalar .undef,[[]]⟩ := by
  obtain ⟨l,r,_,both⟩ := h.2.2
  exact ⟨l.2 a,r.2 b,StreamObserve.accepted_iff.mp (both a b)⟩

theorem single (h : Evidence sys s .generator strict root a b c p) (t : Timing) :
    ∃ u, Runs machine (StreamBuffer.series p.values .loop t) ({},()) () (u,()) ∧
      u.buffer.Ordered ∧ u.buffer.delivered.map Prod.fst = [0,1,2] ∧
      u.buffer.find 2 = some (.reject p.values.error) ∧
      ∀ id, ∃ v, Runs machine (StreamBuffer.submitAt .loop id) (u,()) () (v,()) ∧
        v.sent = elements ∧ v.buffer.pending = [] ∧
        v.buffer.delivered = u.buffer.delivered ++ [(id,AsyncGeneratorRequests.ended)] := by
  obtain ⟨prod,_⟩ := h.2.2
  obtain ⟨ran,fifo,_⟩ := StreamProduce.drained prod t
  exact ⟨_,ran,fifo,(StreamBuffer.drained ran).2.2.2.1,rfl,StreamBuffer.next_done ran⟩

end JsProof.JSCert.Registered.StreamFile

import Test262ModuleDeliveryRun

/-!
Complete source and link evidence for an eager setup followed by a
dynamic deferred request. Successful evaluation and the two comparison
snapshots are independent of support in the host's module parser.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.ModuleDelivery
open Modules (File)
open ModuleDeferredGraph (Context)

def check (files : List File) : Bool := Id.run do
  let some p := Read.decode files | return false
  let some v := prepare p | return false
  let some (t,_) := p.action v.complete | return false
  return ModuleSourceBinding.unique files && p.closed &&
    decide (Modules.link p.graph.database p.name = some .ready) &&
    decide (Modules.link p.graph.database p.entry.target = some .ready) && p.checks v t

structure Verified (files : List File) (p : Program) (v : Visit) (t : Context) : Prop where
  parsed : Read.Reads files p
  unique : ModuleSourceBinding.unique files = true
  shape : p.closed = true
  entry : Modules.Links p.graph.database p.name .ready
  linked : Modules.Links p.graph.database p.entry.target .ready
  started : Prepared p v
  reached : ∃ value : ModuleDeferredGraph.Value, p.action v.complete = some (t,value)
  observation : Observed p v t

def Pass (files : List File) : Prop := ∃ p v t, Verified files p v t

theorem sound {files} (h : check files = true) : Pass files := by
  unfold check at h
  cases parsed : Read.decode files with
  | none => rw [parsed] at h; contradiction
  | some p =>
    rw [parsed] at h
    cases ready : prepare p with
    | none => simp only [ready] at h; contradiction
    | some v =>
      simp only [ready] at h
      cases reached : p.action v.complete with
      | none => rw [reached] at h; contradiction
      | some pair =>
        obtain ⟨t,value⟩ := pair
        rw [reached] at h
        change (_ && _ && _ && _ && p.checks v t) = true at h
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := h
        exact ⟨p,v,t,Read.decoded parsed,a,b,Modules.link_sound c,Modules.link_sound d,
          prepared ready,⟨value,reached⟩,observed reached e⟩

theorem Verified.no_call {files p v t n} (ok : Verified files p v t)
    (watched : p.entry.count = some n) :
    n = 0 ∧ Queue.run true (!v.list.isEmpty) = some (n,false) := by
  have h := ok.observation.count
  rw [watched] at h
  change n = 0 at h
  cases h
  exact ⟨rfl,Queue.quiet ..⟩

end JsProof.Test262.ModuleDelivery

import JModelProxyKeyMissing

/-! A definition destination exists before OwnPropertyKeys.
The getOwnPropertyDescriptors result is allocated only afterwards.
Both consume the same ordered missing-report machine. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyKeySequence
open Objects (Heap ObjectId Object Descriptor Key Outcome)
open Objects.Properties (Fields)
open Objects.Integrity (ordinary Task)
open Flow.Effect (Implements)
open Flow.Linear (machine effect runs_iff sequence)
open Flow.ObjectEffect (next chain)
open ProxyTransfer (Code Feeds)
open ProxyCommit (Stage stage)
variable {S A : Type}
open Test262.ProxyKeyOrder
open Test262.IntegrityHandler (target proxy trap handler receives)
variable {m : Trap} {i j f : ObjectId} {h t u : World} {k : Key} {fields : Fields}
open TransferVM (Walk)
open ProxyCommit (Command expect)
open Flow (Runs)

def allocate : Flow.Linear.Code World ObjectId :=
  .read fun h =>
    let created := h.allocate Test262.IntegrityHandler.plain
    .write created.2 (.done created.1)

def Allocated (h : World) (i : ObjectId) (t : World) :=
  Runs machine allocate h i t ∧ h.node i = none ∧
    t.node i = some Test262.IntegrityHandler.plain

theorem allocated : Allocated h i t ↔ h.allocate Test262.IntegrityHandler.plain = (i,t) := by
  rw [Allocated,runs_iff]
  change some (h.allocate Test262.IntegrityHandler.plain) = some (i,t) ∧ _ ↔ _
  rw [Option.some.injEq]
  constructor
  · exact fun hit => hit.1
  · intro site
    have fresh := h.allocate_fresh Test262.IntegrityHandler.plain
    have node := h.node_allocate Test262.IntegrityHandler.plain
    rw [site] at fresh node
    exact ⟨site,fresh,node⟩

def Collected (m : Trap) (h : World) (c : Collection) (t : World) :=
  match c with
  | .define =>
    ∃ i a ks b, Allocated h i a ∧ Stage ((methods m).keys proxy) a ks b ∧
      Walk (miss m) b ks t ∧ Objects.Properties.Writes i t [] (.normal (.object i),t)
  | .describe =>
    ∃ ks a i b, Stage ((methods m).keys proxy) h ks a ∧ Allocated a i b ∧
      Walk (miss m) b ks t

theorem collected {c} : Gathered m h c t ↔ Collected m h c t := by
  constructor
  · intro seen
    cases seen with
    | define site keys steps written =>
      exact ⟨_,_,_,_,allocated.mpr site,listed.mpr keys,misses.mpr steps,written⟩
    | describe keys site steps =>
      exact ⟨_,_,_,_,listed.mpr keys,allocated.mpr site,misses.mpr steps⟩
  · cases c with
    | define =>
      rintro ⟨i,a,ks,b,site,keys,steps,written⟩
      exact .define (allocated.mp site) (listed.mp keys) (misses.mp steps) written
    | describe =>
      rintro ⟨ks,a,i,b,keys,site,steps⟩
      exact .describe (listed.mp keys) (allocated.mp site) (misses.mp steps)

end JsProof.JSCert.Registered.ProxyKeySequence

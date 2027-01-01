import FlowClassLayout
import Test262ComputedOrderStore

/-! The order of the default constructor properties affects enumeration.
    Allocate both identities, then install each descriptor in order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedOrder.OrderFlow
open Values Objects Classes.ClassFlow
open Classes (Store)
open Classes.WithComputed (constantBody applyAccess)
open Flow (Runs)

variable {h t : Store} {env : Env} {f : Frame}

theorem unpack {A B : Type} {f : A → Option B} {m : Option A} {v : B}
    (eq : m >>= f = some v) : ∃ a, m = some a ∧ f a = some v := by
  cases m with
  | none => cases eq
  | some a => exact ⟨_,rfl,eq⟩

theorem repack {A B : Type} {f : A → Option B} {m : Option A} {a : A} {v : B}
    (first : m = some a) (last : f a = some v) : m >>= f = some v := by
  cases first
  exact last

def fresh (obj : Object) : ProgramStep ObjectId :=
  .action (fun h => some (h.allocate obj)) "allocate object"

def link (site : Site) : ProgramStep Frame :=
  (fresh {}).bind fun c =>
  (fresh {}).bind fun p =>
  (commit (fun h => Classes.define h c "length"
    (.data (.primitive (.number (.ofNat 0))) false false true)) ()).bind fun _ =>
  (commit (fun h => Classes.define h c "name"
    (.data (.primitive (.text [67])) false false true)) ()).bind fun _ =>
  (commit (fun h => Classes.define h c "prototype"
    (.data (.object p) false false false)) ()).bind fun _ =>
  commit (fun h => Classes.define h p "constructor" (.data (.object c) true false true))
    ⟨site,c,p⟩

def begin : Site → ProgramStep Frame
  | .literal => (fresh {}).bind fun id => .done ⟨.literal,id,id⟩
  | site => link site

theorem begin_iff {site} :
    Runs machine (begin site) Classes.empty f t ↔ ComputedOrder.begin site = some (f,t) := by
  cases site with
  | literal =>
    rw [begin,fresh,allocate_step,Runs.done_iff,ComputedOrder.begin,Option.some.injEq,pair_iff]
  | «instance» | staticClass =>
    dsimp only [begin,link,fresh,ComputedOrder.begin]
    rw [allocate_step,allocate_step,commit_bind]
    constructor
    · rintro ⟨_,length,more⟩
      obtain ⟨_,name,more⟩ := commit_bind.mp more
      obtain ⟨_,proto,last⟩ := commit_bind.mp more
      exact repack length (repack name
        (repack proto ((commit_iff ..).mp last)))
    · intro started
      obtain ⟨_,length,more⟩ := unpack started
      obtain ⟨_,name,more⟩ := unpack more
      obtain ⟨_,proto,last⟩ := unpack more
      exact ⟨_,length,commit_bind.mpr ⟨_,name,commit_bind.mpr
        ⟨_,proto,(commit_iff ..).mpr last⟩⟩⟩

end JsProof.Test262.ComputedOrder.OrderFlow

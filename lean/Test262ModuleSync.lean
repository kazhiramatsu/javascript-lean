import Test262ModuleSyncRun
import Test262ModuleSourceExport

/-!
Complete graph evidence for the blocked namespace read. Even a side
effect in a dependency *before* the offending edge must not happen.
Quantify over the prospective evaluation and the state it would receive.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleSync
open Modules (File)

def check (async : Bool) (files : List File) : Bool := Id.run do
  let some p := Read.decode files | return false
  let some (.ready visited) := p.loaded | return false
  let some e := event p | return false
  let some s := enter p e | return false
  return ModuleSourceBinding.unique files && decide (visited.length = files.length) &&
    decide (Modules.link p.db p.name = some .ready) && decide (e.async = async) &&
    decide (ready (outside p e) e.target = some false) && leave p e s

structure Verified (async : Bool) (files : List File) (p : Program) (e : Event) : Prop where
  parsed : Read.Reads files p
  distinct : ModuleSourceBinding.unique files = true
  loaded : ∃ visited, Modules.Loads p.db [] [p.name] (.ready visited) ∧ visited.length = files.length
  linked : Modules.Links p.db p.name .ready
  assertions : event p = some e
  metadata : e.async = async
  position : ∃ s, Between p e s
  blocked : Checks (outside p e) [] [e.target] false
  no_success : ¬ Checks (outside p e) [] [e.target] true
  fault : ∀ {σ α : Type} (body : σ → Except Runtime.Error α × σ) (initial : σ),
    demand (outside p e) e.target body initial = some (.error .typeError,initial)

def Pass (async : Bool) (files : List File) : Prop :=
  ∃ p e, Verified async files p e

theorem sound {async files} (ok : check async files = true) : Pass async files := by
  unfold check at ok
  simp only [Id.run,pure] at ok
  split at ok
  next p parsed =>
    split at ok
    next visited load =>
      split at ok
      next e found =>
        split at ok
        next jobs a =>
          simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at ok
          obtain ⟨⟨⟨⟨⟨names,count⟩,link⟩,metadata⟩,no⟩,b⟩ := ok
          exact ⟨p,e,Read.decoded parsed,names,⟨visited,Modules.load_sound load,count⟩,
            Modules.link_sound link,found,metadata,⟨jobs,placed a b⟩,
            (refused no).1,(refused no).2,fun f s => untouched no f s⟩
        · contradiction
      · contradiction
    · contradiction
  · contradiction

theorem Verified.flag {async files p e} (h : Verified async files p e) :
    demand (outside p e) e.target (fun _ => (.ok (),true)) false =
      some (.error .typeError,false) := h.fault _ _

theorem Verified.skip_body {async files p e} (h : Verified async files p e)
    (a b : σ → Except Runtime.Error α × σ) (s : σ) :
    demand (outside p e) e.target a s = demand (outside p e) e.target b s :=
  (h.fault a s).trans (h.fault b s).symm

end JsProof.Test262.ModuleSync

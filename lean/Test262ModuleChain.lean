import Test262ModuleChainCall
import Test262ModuleChainJobs
import Test262ModuleNamespaceInternal
import Test262ModuleTreeSyntax

/-!
Optional call sites in the main module cannot await or mutate the
namespace. Validate the requested dependency, including its empty list
of source statements, before using the shared fulfillment theorem.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
namespace JsProof.Test262.ModuleChain
open Modules (File)
open ModuleLive (database instantiate)

def graph (name : String) : ModuleLive.Graph := [⟨name,[]⟩]
def db (name : String) := database (graph name)

def validate (f g : File) (cs : List Attempt) :=
  ModuleSourceBinding.unique [f,g] &&
  !(requests cs).isEmpty && (requests cs).all (fun id => decide (id = g.name)) &&
  decide (Modules.tokenizeModule g.source = some []) &&
  decide (Modules.link (db g.name) g.name = some .ready) &&
  decide (ModuleNamespace.has (db g.name) g.name (.name "then") = some false)

def check : List File → Bool
  | [f,g] => Id.run do
    let some cs := Read.parse f.source | return false
    let some _ := instantiate (db g.name) (graph g.name) | return false
    return validate f g cs
  | _ => false

structure Supplied (f g : File) (cs : List Attempt) : Prop where
  unique : ModuleSourceBinding.unique [f,g] = true
  requested : (requests cs).isEmpty = false
  exactNames : ∀ name ∈ requests cs, name = g.name
  empty : Runtime.Lex.Scanned false true (bytes g.source) []
  linked : Modules.Links (db g.name) g.name .ready
  noThen : ModuleNamespace.has (db g.name) g.name (.name "then") = some false

theorem supplied {f g cs} (ok : validate f g cs = true) : Supplied f g cs := by
  simp only [validate,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨u,s⟩,a⟩,e⟩,l⟩,t⟩ := ok
  exact ⟨u,s,fun n h => of_decide_eq_true (ModuleTree.all_checked a n h),
    Modules.tokenized e,Modules.link_sound l,t⟩

structure Verified (f g : File) (cs : List Attempt) (s : ModuleLive.Env) : Prop where
  caller : ∃ ts, Optional.lex f.source = .ok ts ∧ Read.calls 64 ts = some cs
  input : Supplied f g cs
  created : instantiate (db g.name) (graph g.name) = some s
  evaluated : ModuleLive.Runs (db g.name) s (graph g.name) s
  synchronous : Assertions f.name cs
  asynchronous : Jobs.AllOrders (requests cs).length

def Pass (files : List File) : Prop :=
  ∃ f g cs s, files = [f,g] ∧ Verified f g cs s

theorem sound {files} (ok : check files = true) : Pass files := by
  match files with
  | [f,g] =>
    rw [check] at ok
    cases h : Read.parse f.source with
    | none => rw [h] at ok; contradiction
    | some cs =>
      simp only [h] at ok
      cases i : instantiate (db g.name) (graph g.name) with
      | none => rw [i] at ok; contradiction
      | some s =>
        rw [i] at ok
        exact ⟨f,g,cs,s,rfl,Read.parsed h,supplied ok,i,
          .next .done .done,assertions _ _,Jobs.all_orders _⟩
  | [] | [_] | _::_::_::_ => contradiction

end JsProof.Test262.ModuleChain

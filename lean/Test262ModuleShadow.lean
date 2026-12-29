import Test262ModuleShadowTransfer

/-!
Closed ShadowRealm.importValue clients. Link the provided dependency in
the target realm and identify the actual source of a rejection before
checking the caller. A missing host file is never an accepted rejection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
namespace JsProof.Test262.ModuleShadow
open Modules (File)
open ModuleSourceBinding.Read (parse Parsed parsed)

def emptyTable (name : String) : Modules.Table := ModuleLive.database [⟨name,[]⟩]

def evaluate (name key : String) : Dependency → Option Projection
  | .variableDecl x n => exported name key x n
  | .raises msg =>
    if Modules.link (emptyTable name) name = some .ready then some (.raised msg) else none
  | .badSequence => some .syntax

def site := Modules.Site.adjacentIdentifiers false

structure BadSource (g : File) : Prop where
  rejected : Modules.javascript g.source = some (.invalid site)
  forbidden : ¬ Modules.Permitted site
  failure : Modules.Loads [(g.name,.invalid site)] [] [g.name] (.failed g.name site)

theorem bad_source {g} (ok : parse Read.dependency g = some .badSequence) : BadSource g := by
  obtain ⟨ts,h,read⟩ := Objects.Assign.bind_some_iff.mp ok
  obtain ⟨_,_,_,_,_,_,invalid⟩ := Read.syntax_error read
  refine ⟨?_,Modules.Site.excluded rfl,.failed rfl ?_⟩
  · simp only [Modules.javascript,h,Bind.bind,Option.bind,invalid]
    rfl
  · rw [Modules.findSource,ite_eq_left rfl]

inductive LoadedDependency (g : File) (key : String) : Dependency → Projection → Prop where
  | bound : Loaded g.name key x n s t r → LoadedDependency g key (.variableDecl x n) r
  | thrown : Modules.Links (emptyTable g.name) g.name .ready →
      LoadedDependency g key (.raises msg) (.raised msg)
  | invalid : BadSource g → LoadedDependency g key .badSequence .syntax

theorem evaluated {g : File} {key d r} (src : parse Read.dependency g = some d)
    (ok : evaluate g.name key d = some r) : LoadedDependency g key d r := by
  cases d with
  | variableDecl x n =>
    obtain ⟨_,_,proof⟩ := loaded ok
    exact .bound proof
  | raises msg =>
    rw [evaluate] at ok
    split at ok
    next h => cases ok; exact .thrown (Modules.link_sound h)
    · contradiction
  | badSequence => rw [evaluate] at ok; cases ok; exact .invalid (bad_source src)

def check : List File → Bool
  | [f,g] => Id.run do
    let some c := parse Read.client f | return false
    let some d := parse Read.dependency g | return false
    let some r := evaluate g.name c.key d | return false
    return ModuleSourceBinding.unique [f,g] && decide (c.request = g.name) && accepts c.expected r
  | _ => false

structure Verified (f g : File) (c : Client) (d : Dependency) (r : Projection) : Prop where
  caller : Parsed Read.client f c
  guest : Parsed Read.dependency g d
  unique : ModuleSourceBinding.unique [f,g] = true
  requested : c.request = g.name
  loaded : LoadedDependency g c.key d r
  observed : ∀ innerLate outerLate, Delivered r c.expected innerLate outerLate

def Pass (files : List File) :=
  ∃ f g c d r, files = [f,g] ∧ Verified f g c d r

theorem sound {files} (ok : check files = true) : Pass files := by
  match files with
  | [f,g] =>
    rw [check] at ok
    cases root : parse Read.client f with
    | none => rw [root] at ok; contradiction
    | some c =>
      simp only [root] at ok
      cases guest : parse Read.dependency g with
      | none => rw [guest] at ok; contradiction
      | some d =>
        simp only [guest] at ok
        cases call : evaluate g.name c.key d with
        | none => rw [call] at ok; contradiction
        | some r =>
          rw [call] at ok
          change (_ && _ && accepts c.expected r) = true at ok
          simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
          exact ⟨f,g,c,d,r,rfl,parsed root,parsed guest,ok.1.1,ok.1.2,
            evaluated guest call,delivered ok.2⟩
  | [] | [_] | _::_::_::_ => contradiction

end JsProof.Test262.ModuleShadow

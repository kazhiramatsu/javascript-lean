import Test262DynamicOptionSource
import Test262DynamicOptionDelivery

/-!
Positive async Script plus one supplied dependency. Every checked module request is issued with the dependency's own name and attributes. Link and execute that module once. The live default, synchronous checks and both terminal branches are tied to the same parsed program. Reuse the strictly checked source for both modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Load
open Objects.Assign (bind_some_iff)
open ModuleTree (allowed)
open ModuleDynamic (returned)
open Modules (File)

def replay (strict : Bool) (root dep : File) : Option Bool := do
  guard (Modules.distinct [root.name,dep.name])
  let p ← Read.decode root.source
  guard (p.form.allowed strict)
  let kind ← format dep
  guard (launch dep kind p)
  let module_ ← load dep
  return p.evaluate module_.number

def check (strict : Bool) : List File → Bool
  | [root,dep] => decide (replay strict root dep = some true)
  | _ => false

structure Completed (strict : Bool) (root dep : File) (p : Program) (m : Namespace) : Prop where
  names : Modules.distinct [root.name,dep.name] = true
  source : Read.Parsed strict root.source p
  issued : Launched dep m.format p
  module_ : Loaded dep m
  asserted : Verified p m.number
  done : ∀ early together, Delivered (p.evaluate m.number) early together p.form.route
    ⟨[returned],[],0⟩

def Pass (strict : Bool) (files : List File) : Prop :=
  ∃ root dep p m, files = [root,dep] ∧ Completed strict root dep p m

theorem sound {strict files} (ok : check strict files = true) : Pass strict files := by
  match files with
  | [] => cases ok
  | [_] => cases ok
  | _::_::_::_ => cases ok
  | [root,dep] =>
    have h : replay strict root dep = some true := of_decide_eq_true ok
    unfold replay at h
    obtain ⟨_,names,h⟩ := bind_some_iff.mp h
    obtain ⟨p,decoded,h⟩ := bind_some_iff.mp h
    obtain ⟨_,strictOk,h⟩ := bind_some_iff.mp h
    obtain ⟨kind,file,h⟩ := bind_some_iff.mp h
    obtain ⟨_,calls,h⟩ := bind_some_iff.mp h
    obtain ⟨m,loaded_,h⟩ := bind_some_iff.mp h
    have facts := loaded loaded_
    have passes : p.evaluate m.number = true := Option.some.inj h
    cases Option.some.inj (file.symm.trans facts.name)
    exact ⟨root,dep,p,m,rfl,allowed names,Read.parsed decoded (allowed strictOk),
      launched (allowed calls),facts,verified passes,fun a b => (once p m.number a b).mpr passes⟩

theorem both {files} (ok : check true files = true) : ∀ strict, Pass strict files := by
  obtain ⟨root,dep,p,m,eq,pass⟩ := sound ok
  exact fun strict => ⟨root,dep,p,m,eq,{pass with source := Read.weak pass.source strict}⟩

theorem Completed.readDefault {strict root dep p m}
    (pass : Completed strict root dep p m) :
    ModuleLive.readExport (m.db dep) m.env dep.name "default" =
      some (.value (.scalar (.number p.expected))) := by
  cases pass.asserted.first with
  | sameValue same =>
    have eq := Values.Datum.number.inj ((Harness.same_iff _ _).mp same)
    rw [pass.module_.value,eq]

theorem Completed.quiet {strict root dep p m} (pass : Completed strict root dep p m)
    {early together out} (r : Delivered (p.evaluate m.number) early together p.form.route out) :
    out = ⟨[returned],[],0⟩ :=
  r.exact.trans ((pass.done early together).exact.symm)

end JsProof.Test262.DynamicOption.Load

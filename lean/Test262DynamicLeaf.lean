import Test262DynamicActiveRun

/-!
An active expression with exactly one literal dependency and no promise observers. The certificate binds both raw sources, the linked and evaluated empty module, the absence of a then export, a resolved namespace and an empty unhandled set.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicLeaf
open DynamicActive
open Modules (File)

def condition (strict : Bool) (source dep : File) (p : DynamicActive.Program) : Bool :=
  p.allowed strict && target source dep &&
    match p.expr with
    | .literal text _ => decide (Modules.Parse.ascii text = some dep.name)
    | .nested .. => false

def check (strict : Bool) : List File → Bool
  | [source,dep] =>
    match Read.decode source.source with
    | some p => condition strict source dep p
    | none => false
  | _ => false

structure Success (strict : Bool) (source dep : File) (p : DynamicActive.Program) (last : Tasks) : Prop where
  script : Entered strict source.source p
  graph : Available source dep
  request : ∃ text tail, p.expr = .literal text tail ∧ Modules.Parse.ascii text = some dep.name
  noOtherRequest : (p.snapshot strict).batch.requests.length = 1
  answer : prepare (.file dep.name) (p.snapshot strict).batch.requests = some [resolved]
  delivered : Finishes p.expr [resolved] last
  namespaceValue : last.lookup 0 = some (.settled (.fulfilled (.object 0)))
  clean : last.unhandled = []

def Pass (strict : Bool) (files : List File) : Prop :=
  ∃ source dep p last, files = [source,dep] ∧ Success strict source dep p last

theorem single {strict : Bool} {source dep : File} {p : DynamicActive.Program}
    (read : Read.decode source.source = some p)
    (h : condition strict source dep p = true) :
    Success strict source dep p (settledOne resolved) := by
  rw [condition,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨ok,graph⟩,test⟩ := h
  have sourceText := entered strict read ok
  cases eq : p.expr with
  | nested => rw [eq] at test; cases test
  | literal text tail =>
    rw [eq] at test
    have same : Modules.Parse.ascii text = some dep.name := of_decide_eq_true test
    obtain ⟨finish,result⟩ := one text tail resolved rfl
    refine ⟨sourceText,available graph,⟨text,tail,eq,same⟩,?_,?_,?_,result,rfl⟩
    · change (ready p.expr).requests.length = 1
      rw [eq]; rfl
    · change prepare (.file dep.name) (ready p.expr).requests = _
      rw [eq]
      exact prepared same tail
    · rw [eq]
      exact finish

theorem casesOf {strict files} (ok : check strict files = true) :
    ∃ source dep p, files = [source,dep] ∧ Read.decode source.source = some p ∧
       condition strict source dep p = true := by
  match files with
  | [source,dep] =>
    rw [check] at ok
    cases read : Read.decode source.source with
    | none => rw [read] at ok; cases ok
    | some p => rw [read] at ok; exact ⟨source,dep,p,rfl,read,ok⟩
  | [] | [_] | _ :: _ :: _ :: _ => cases ok

theorem sound {strict files} (h : check strict files = true) : Pass strict files := by
  obtain ⟨source,dep,p,rfl,read,ok⟩ := casesOf h
  exact ⟨source,dep,p,_,rfl,single read ok⟩

theorem both {files} (h : check true files = true) : ∀ strict, Pass strict files := by
  intro strict
  obtain ⟨source,dep,p,rfl,read,ok⟩ := casesOf h
  refine ⟨source,dep,p,_,rfl,single read ?_⟩
  rw [condition,Bool.and_eq_true,Bool.and_eq_true] at ok ⊢
  exact ⟨⟨allowed_sloppy ok.1.1 strict,ok.1.2⟩,ok.2⟩

end JsProof.Test262.DynamicLeaf

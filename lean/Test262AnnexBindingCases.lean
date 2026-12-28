import Test262AnnexBindingReadback

/-!
Observations are taken at different points: the enclosing let survives, the catch variable is gone when f is called, the parameter initially contains its supplied argument, and a fresh local cannot be read from global code. Derive the exact readings for arbitrary supported literal arguments and forms.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexBinding
open AnnexEval (V Home Form Literal bindings get evaluate)
open AnnexConflict (start restore aliases)
open GeneratorMeta (num str key repack unpack)

def throwValue : V := .primitive .null

def withCatch (home : Home) (n : Nat) (form : Form) : Option Output := do
  let s ← bindings .absent home true (aliases [⟨.simpleCatch,.f⟩] form.declarations) {}
  let x ← get s home .f
  let (.normal _,t) ← TryFlow.run .undef (TryFlow.raise throwValue)
    (some (catchHandler home form (.number n))) none s | none
  let y ← get t home .f
  let kind ← evaluate t y .functionType
  let result ← evaluate t y .call
  pure ⟨restore home t,{},[x,kind,result]⟩

def catchResult (home : Home) (n : Nat) (form : Form) : Output :=
  let s := published home (initialized home form) (.number n)
  ⟨restore home s,{},[.undef,str "function",num n]⟩

theorem catch_reads (home n form) :
    withCatch home n form = some (catchResult home n form) := by
  have ran := TryFlow.run_iff.mpr (caught home form (.number n) throwValue)
  have installed := into_binding home form (.number n)
  exact repack (simple_catch home form) (repack (before_catch home form)
    (repack ran (repack installed.target (repack (recognizable installed.call)
      (repack installed.call rfl)))))

def withLet (home : Home) (n : Nat) (form : Form) : Option Output := do
  let s ← bindings .absent home true (aliases [⟨.scriptLet,.f⟩] form.declarations) {}
  let inner := AnnexConflict.Inner.mk [num n] s
  let x ← inner.env.head?
  let some .f := form.selected | none
  let restored := AnnexConflict.leave (AnnexConflict.shadow .undef inner)
  let y ← restored.env.head?
  let t := (AnnexConflict.leave restored).state
  match home with
  | .caller => two t "after" x y false
  | .global => pure ⟨t,{},[x,y]⟩

def letResult (home : Home) (n : Nat) (form : Form) : Output :=
  let out := AnnexConflict.after (start home form)
  let snaps := match home with
    | .caller => complete "after" (num n) (num n)
    | .global => {}
  ⟨restore home out,snaps,[num n,num n]⟩

theorem let_reads (home n form) : withLet home n form = some (letResult home n form) := by
  refine repack (lexical home form) (repack (x := num n) rfl ?_)
  rw [AnnexEval.selects]
  refine repack (x := num n) rfl ?_
  cases home <;> rfl

inductive Experiment where
  | lexicalScope (home : Home)
  | catchScope (home : Home)
  | existingParameter
  | freshLocal
  deriving Lean.ToExpr

structure Program where
  site : Experiment
  n : Nat
  form : Form
  expected : List Literal
  deriving Lean.ToExpr

def run (p : Program) : Option Output :=
  match p.site with
  | .lexicalScope h => withLet h p.n p.form
  | .catchScope h => withCatch h p.n p.form
  | .existingParameter => withParam p.n p.form
  | .freshLocal => newBinding p.n p.form

def result (p : Program) : Output :=
  match p.site with
  | .lexicalScope h => letResult h p.n p.form
  | .catchScope h => catchResult h p.n p.form
  | .existingParameter => paramResult p.n p.form
  | .freshLocal => initResult p.n p.form

theorem result_eq (p) : run p = some (result p) := by
  rw [run,result]
  cases p.site with
  | lexicalScope => exact let_reads ..
  | catchScope => exact catch_reads ..
  | existingParameter => exact parameter_reads ..
  | freshLocal => exact fresh_reads ..

def check (p : Program) := decide ((result p).values = p.expected.map Literal.value)

def Observed (p : Program) :=
  ∃ out, run p = some out ∧ out.values = p.expected.map Literal.value ∧
    (p.site = .freshLocal → AnnexConflict.Missing out.scope ∧
      out.captured.own (key "f") = none)

theorem check_iff {p} : check p = true ↔ Observed p := by
  rw [check,decide_eq_true_eq]
  constructor
  · intro ok
    refine ⟨_,result_eq p,ok,?_⟩
    intro h
    rw [result,h]
    exact ⟨no_leak ..,(snapshots_disjoint ..).1⟩
  · rintro ⟨out,ok,obs,_⟩
    rw [Option.some.inj ((result_eq p).symm.trans ok)]
    exact obs

end JsProof.Test262.AnnexBinding

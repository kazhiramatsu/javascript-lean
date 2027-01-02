import FlowAnnexLocalCell
import Test262AnnexLocalGlobal

/-!
Two lexical declarations share one slot. Both objects are allocated
before the case test. The allowed duplicate declarations are checked
separately from the two forbidden var replacements. Neither replacement
can create a global alias under B.3.2.4 through B.3.2.6.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option maxRecDepth 18000
namespace JsProof.Test262.AnnexLocalComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal Block)
open GeneratorMeta (num key str ascii)
open LexicalInit (Store reserve initialized)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t u : State} {v r q : V} {strict flag selection : Bool} {a b n i : Nat}


open AnnexLocal (wellDeclared)
def together (i : Nat) (a b : V) : Code Store Unit :=
  (create i a).bind fun _ => (load i).bind fun _ => replace i b

theorem together_eq (i : Nat) (a b : V) (s : Store) :
    store (together i a b) s = AnnexLocal.repeated i a b s := by
  rw [together,store_prefix (create_eq ..),store_bind,load_eq,AnnexLocal.repeated,
    (LexicalInit.once i false a b s).1]
  unfold initialCell
  dsimp only [Option.bind,Bind.bind,AnnexLocal.cell]
  rw [LexicalInit.own]
  dsimp only [Option.map,Option.bind,Bind.bind,Pure.pure]
  exact replace_eq ..

theorem last_iff {before after : Store} {a b : V} :
    Trace (together i a b) before () after ↔
      AnnexLocal.repeated i a b before = some after := by
  rw [Trace,store_trace,together_eq]

theorem last (i : Nat) (a b : V) (s : Store) :
    ∃ t, Trace (together i a b) s () t ∧ Trace (load i) t b t ∧
      ∀ j, j ≠ i → LexicalInit.lookup j t = LexicalInit.lookup j s := by
  obtain ⟨_,set,get,rest⟩ := AnnexLocal.last i a b s
  exact ⟨_,last_iff.mpr set,by rw [Trace,trace_iff,load_eq,get];rfl,rest⟩

def setupCase (selection : Bool) : Code Store Unit :=
  if selection then create 1 .undef else .done ()

def compareCases (selection : Bool) : Code Store Unit :=
  if selection then (load 1).bind fun x =>
    insist (!(GeneratorMeta.strict x (num 1))) (insist (!(GeneratorMeta.strict x (num 2))) (.done ()))
  else .done ()

def declareBoth (selection : Bool) : Code State Store :=
  insist (wellDeclared false .function .function) (
    (isolate [] (setupCase selection)).bind fun lexical =>
      (named "a").bind fun a =>
        (named "a").bind fun b =>
          (isolate lexical.2 ((together 0 (.object a) (.object b)).bind fun _ =>
            compareCases selection)).bind fun inner => .done inner.2)

def doubleBlock (selection : Bool) : Code State Unit :=
  (declareBoth selection).bind fun _ =>
    insist (!(wellDeclared false .variableStatement .function)) (
      insist (!(wellDeclared false .function .variableStatement)) (.done ()))

theorem double_eq (selection : Bool) (s : State) :
    store (doubleBlock selection) s = AnnexLocal.doubleBlock selection s := by
  cases selection <;> rfl

theorem stays (done : Trace (doubleBlock selection) s () t) :
    t = (AnnexLocal.named (AnnexLocal.named s "a").2 "a").2 ∧
    t.globals = s.globals ∧ t.locals = s.locals ∧
    (AnnexLocal.named s "a").1 < (AnnexLocal.named (AnnexLocal.named s "a").2 "a").1 := by
  rw [Trace,store_trace,double_eq] at done
  obtain ⟨completed,frames⟩ := AnnexLocal.no_alias selection s
  cases Option.some.inj (done.symm.trans completed)
  exact ⟨rfl,frames⟩

end JsProof.Test262.AnnexLocalComposition

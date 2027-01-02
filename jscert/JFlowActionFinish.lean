import JFlowActionThen

/-!
Statement lists with a proved abrupt exit can be used as complete
function bodies. A returned BigInt and an escaping error remain distinct.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Effects
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula
open Frames Integers Bindings

variable {A B C D : Type} {m : Module} {s t : World} {keys : List String}
  {rights : Rights} {f : InputsByName} {cs : Contracts} {key : String}
  {a b c e : Flow.Expr} {p : Action B} {q : Action D}
  {emit : A → B} {send : C → D} {xs : Journal.Log} {op : Binary}

variable {whole : Bool} {ss : List Stmt} {first second : Stmt} {name : String}
  {w : Bool} {k : B → Action Unit}

def noOp : Pieces.Checked m keys rights whole (Act.pure ()) where
  compute _ := .ok []
  needs _ _ _ := True
  covered := fun _ _ _ => trivial
  runs := fun _ _ => ⟨_,.done,rfl,rfl,.nil,rfl⟩
  required := fun _ _ => trivial

def stop (i : Int) : Pieces.Checked m keys rights whole (Act.stop (.ret (big i))) where
  compute _ := .error (.ok i)
  needs _ _ _ := True
  covered := fun _ _ _ => trivial
  runs := fun _ _ => ⟨_,.done,rfl,rfl,trivial⟩
  required := fun _ _ => trivial

def discarded (arg : Predicate m keys rights e) : Pieces.Piece m keys rights (.expr e) := by
  apply convert (arg.continueWith (whole:=true) (fun _ => Act.pure ()) (fun _ => noOp))
  intro sys s t out
  rw [exec,Act.discard]

def returned (arg : Numeric m keys rights e) : Pieces.Piece m keys rights (.ret e) := by
  apply convert (arg.continueWith (whole:=true) (fun v => Act.stop (.ret v)) stop)
  intro sys s t out
  rw [exec]

def finish (arg : Numeric m keys rights e) (rest : List Flow.Stmt := []) :
    Blocks.Program m keys (.ret e :: rest) rights where
  compute f := (arg.compute f).result
  needs := arg.needs
  covered := arg.covered
  runs := by
    intro cs s input gate scope
    have step := arg.runs gate scope
    refine ⟨Journal.run s (arg.compute input).log,Runs.abrupt ?_,Effects.heap,height⟩
    rw [exec]
    rw [Record.exit] at step
    cases h : (arg.compute input).result <;> rw [h] at step
    · exact Application.stop step
    · exact step.thenDo .done
  required := by
    intro cs s input out t scope run
    rw [execList] at run
    obtain ⟨_,_,first⟩ := Application.prefix_run run
    exact ((returned arg).required scope first).1

def terminal (tail : Blocks.Program m keys ss rights) : Pieces.Body m keys rights ss where
  compute f := .error (tail.compute f)
  needs := tail.needs
  covered := tail.covered
  runs := by
    intro cs s f gate scope
    obtain ⟨t,ran,same,len⟩ := tail.runs gate scope
    exact ⟨t,ran,same,len,trivial⟩
  required := tail.required

def program (tail : Pieces.Body m keys rights ss) (value : InputsByName → Answer)
    (ends : ∀ f, tail.compute f = .error (value f)) : Blocks.Program m keys ss rights where
  compute := value
  needs := tail.needs
  covered := tail.covered
  runs := by
    intro cs s f gate scope
    obtain ⟨t,ran,same,len,_⟩ := tail.runs gate scope
    rw [ends] at ran
    exact ⟨t,ran,same,len⟩
  required := tail.required

theorem finish_iff (arg : Numeric m keys rights e) (scope : Scope m s keys f rights)
    {out : Flow.Exit Unit} :
    Runs (guarded m cs) (execList m (.ret e :: ss)) s out t ↔
      arg.needs cs s.heap f ∧ out = .error (Blocks.signal (arg.compute f).result) ∧
      t = Journal.run s (arg.compute f).log := by
  have done (ok : arg.needs cs s.heap f) :
      Runs (guarded m cs) (execList m (.ret e :: ss)) s
        (.error (Blocks.signal (arg.compute f).result)) (Journal.run s (arg.compute f).log) := by
    have run := arg.runs ok scope
    apply Runs.abrupt
    rw [exec]
    rw [Record.exit] at run
    cases h : (arg.compute f).result <;> rw [h] at run
    · exact Application.stop run
    · exact run.thenDo .done
  constructor
  · intro run
    have ok := (finish arg ss).required scope run
    exact ⟨ok,run.deterministic (done ok)⟩
  · rintro ⟨ok,rfl,rfl⟩; exact done ok

end JsProof.JSCert.FlowBridge.Effects

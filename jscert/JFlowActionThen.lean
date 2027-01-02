import JFlowActionCall

/-!
Turn an expression result into the input of a statement continuation.
The relation keeps either the whole frame stack or only its projection
below the current scope, as required by the statement proof.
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

def progress (first : Record A) (f : InputsByName)
    (rest : A → InputsByName → Pieces.Outcome) : Pieces.Outcome :=
  match first.result with
  | .error err => .error (.error err)
  | .ok x => (rest x (Journal.applyTo f first.log)).map (first.log ++ ·)

def Checked.continueWith (arg : Checked m keys rights emit p)
    (k : B → Action Unit)
    (tail : ∀ x, Pieces.Checked m keys rights whole (k (emit x))) :
    Pieces.Checked m keys rights whole (Act.bind p k) where
  compute f := progress (arg.compute f) f fun x => (tail x).compute
  needs cs h f := arg.needs cs h f ∧ after (arg.compute f).result
    (fun x => (tail x).needs cs h (Journal.applyTo f (arg.compute f).log))
  covered := by
    intro cs ok h f
    exact ⟨arg.covered ok h f,after_iff.mpr (fun x _ => (tail x).covered ok _ _)⟩
  runs := by
    intro cs s f gate scope
    have step := arg.runs gate.1 scope
    rw [Record.exit] at step
    rw [progress]
    cases hit : (arg.compute f).result with
    | error err =>
      rw [hit] at step
      exact ⟨_,Application.stop step,Effects.heap,height,trivial⟩
    | ok x =>
      rw [hit] at step
      have ok := after_iff.mp gate.2 x hit
      have updated := Journal.restored scope (arg.valid f)
      obtain ⟨u,later,same,len,last⟩ := (tail x).runs (by rw [Effects.heap];exact ok) updated
      have endHeap := same.trans Effects.heap
      have endHeight := len.trans height
      dsimp only
      cases out : (tail x).compute (Journal.applyTo f (arg.compute f).log) with
      | error result =>
        rw [out] at later
        exact ⟨u,step.thenDo later,endHeap,endHeight,trivial⟩
      | ok ys =>
        rw [out] at later last
        refine ⟨u,step.thenDo later,endHeap,endHeight,(arg.valid f).append last.1,?_⟩
        rw [Journal.append]
        exact last.2
  required := by
    intro cs s f out t scope run
    obtain ⟨_,_,first⟩ := Application.prefix_run run
    have ok := arg.required scope first
    refine ⟨ok,after_iff.mpr ?_⟩
    intro x hit
    have step := arg.runs ok scope
    rw [Record.exit,hit] at step
    have updated := Journal.restored scope (arg.valid f)
    have last := (tail x).required updated ((Application.next_iff step).mp run)
    rw [Effects.heap] at last
    exact last

def convert {u v : Action Unit} (code : Pieces.Checked m keys rights whole u)
    (same : ∀ {sys : Machine} {s t out}, Runs sys v s out t ↔ Runs sys u s out t) :
    Pieces.Checked m keys rights whole v where
  compute := code.compute
  needs := code.needs
  covered := code.covered
  runs := by
    intro cs s f gate scope
    obtain ⟨t,ran,eff⟩ := code.runs gate scope
    exact ⟨t,same.mpr ran,eff⟩
  required := fun scope run => code.required scope (same.mp run)

theorem Checked.then_iff (arg : Checked m keys rights emit p)
    (tail : ∀ x, Pieces.Checked m keys rights whole (k (emit x)))
    (scope : Scope m s keys f rights) :
    (∃ out t, Runs (guarded m cs) (Act.bind p k) s out t) ↔
      arg.needs cs s.heap f ∧ ∀ x, (arg.compute f).result = .ok x →
        (tail x).needs cs s.heap (Journal.applyTo f (arg.compute f).log) := by
  rw [← after_iff]
  let code := arg.continueWith k tail
  constructor
  · rintro ⟨out,t,run⟩
    exact code.required scope run
  · intro ok
    obtain ⟨t,ran,_⟩ := code.runs ok scope
    exact ⟨_,_,ran⟩

end JsProof.JSCert.FlowBridge.Effects

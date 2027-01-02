import JFlowActionBranch

/-!
An initializer may change earlier bindings. Only later writes to
the freshly declared name are hidden when its block is popped.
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

def extend (w : Bool) (name : String)
    (tail : Pieces.Body m (name :: keys) (shadow rights name w) ss) (x : Int) :
    Pieces.Checked m keys rights false
      (Act.bind (Act.declare w name (big x)) (fun _ => execList m ss)) where
  compute f := (tail.compute (put name x f)).map (Journal.hide name)
  needs cs h f := tail.needs cs h (put name x f)
  covered := fun ok _ _ => tail.covered ok _ _
  runs := by
    intro cs s f gate frame
    have start : Runs (guarded m cs) (Act.declare w name (big x)) s (.ok ())
        (Locals.extend s w name x) := Locals.entered frame.base
    obtain ⟨t,ran,same,len,eff⟩ := tail.runs (s:=Locals.extend s w name x) gate
      (Bindings.extended frame)
    have depth : t.frames.length = s.frames.length := by
      rw [len]
      unfold Locals.extend
      cases s.frames <;> rfl
    cases answer : tail.compute (put name x f) with
    | error result =>
      rw [answer] at ran
      exact ⟨_, start.thenDo ran,same,depth,trivial⟩
    | ok xs =>
      rw [answer] at ran eff
      exact ⟨_,start.thenDo ran,same,depth,eff.1.hide,Eq.trans eff.2 Journal.projection⟩
  required := by
    intro cs s f out t scope run
    have step : Runs (guarded m cs) (Act.declare w name (big x)) s (.ok ())
        (Locals.extend s w name x) := Locals.entered scope.base
    exact tail.required (s := Locals.extend s w name x) (Bindings.extended scope) ((Application.next_iff step).mp run)

def inner (w : Bool) (name : String) (rhs : Numeric m keys rights e)
    (tail : Pieces.Body m (name :: keys) (shadow rights name w) ss) :
    Pieces.Body m keys rights (.declare w name e :: ss) := by
  apply convert (rhs.continueWith
    (fun v => Act.bind (Act.declare w name v) (fun _ => execList m ss)) (extend w name tail))
  intro sys s t out
  rw [execList,exec,Modify.assoc]

def declare (w : Bool) (name : String) (rhs : Numeric m keys rights e)
    (tail : Blocks.Program m (name :: keys) ss (shadow rights name w)) :
    Blocks.Program m keys (.declare w name e :: ss) rights := by
  let result := fun f => step (rhs.compute f).result fun x =>
    tail.compute (put name x (Journal.applyTo f (rhs.compute f).log))
  apply program (inner w name rhs (terminal tail)) result
  intro f
  change progress (rhs.compute f) f
    (fun x => (extend w name (terminal tail) x).compute) = .error (result f)
  unfold result progress step
  cases (rhs.compute f).result <;> rfl

theorem initialized (rhs : Numeric m keys rights e)
    (scope : Scope m s keys f rights) (gate : rhs.needs cs s.heap f)
    {i : Int} (hit : (rhs.compute f).result = .ok i) (name : String) (w : Bool) :
    let next := Locals.extend (Journal.run s (rhs.compute f).log) w name i
    Runs (guarded m cs) (exec m (.declare w name e)) s (.ok ()) next ∧
      Scope m next (name :: keys) (put name i (Journal.applyTo f (rhs.compute f).log))
        (shadow rights name w) := by
  have ran := rhs.runs gate scope
  rw [Record.exit,hit] at ran
  have updated := Journal.restored scope (rhs.valid f)
  refine ⟨?_,Bindings.extended updated⟩
  rw [exec]
  exact ran.thenDo (Locals.entered updated.base)

end JsProof.JSCert.FlowBridge.Effects

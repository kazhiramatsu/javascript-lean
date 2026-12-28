import Test262AnnexBindingSetup

/-!
A simple catch binding is not the target of Annex B publication. The nested block creates its lexical function over the payload cell and copies that function directly to the variable environment. Contrast the independent enclosing let, which suppresses the copy.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexBinding
open AnnexEval (State V Home Form Literal write allocate enter Installed)
open AnnexConflict (shadow start)
open GeneratorMeta (key num str repack)

def publishTo (home : Home) (s : State) (v : V) :=
  match home with
  | .caller => {s with locals := s.locals.set .f v}
  | .global =>
    {s with globals := s.globals.put (key "f") (.data v true true true)}

def published (home : Home) (s : State) (b : Literal) :=
  let e := enter s b
  publishTo home e.state e.localF

theorem into_local (x : V) (form b) :
    Installed .caller b (localState form x)
      (published .caller (localState form x) b) :=
  AnnexEval.publish_iff.mp rfl

theorem into_binding (home form b) :
    Installed home b (initialized home form)
      (published home (initialized home form) b) := by
  apply AnnexEval.publish_iff.mp
  cases form <;> cases home <;> rfl

theorem into_lexical (form home x) :
    let env := AnnexConflict.Inner.mk [x] (start home form)
    let out := AnnexConflict.leave (shadow .undef env)
    out.env = [x] ∧ AnnexConflict.Missing out.state :=
  ⟨rfl,AnnexConflict.remains (AnnexConflict.unbound ..)⟩

def catchHandler (home : Home) (form : Form) (b : Literal) : TryFlow.Handler State V :=
  fun thrown s => do
    let some .f := form.selected | none
    let lexical := shadow b ⟨[thrown],s⟩
    let some value := lexical.env.head? | none
    let t ← write home .f value lexical.state
    pure (.normal (AnnexEval.blockValue form),t)

theorem handler_publishes (home form b thrown) :
    catchHandler home form b thrown (initialized home form) =
      some (.normal (AnnexEval.blockValue form),
        published home (initialized home form) b) := by
  rw [catchHandler,AnnexEval.selects]
  exact repack (into_binding home form b).frame rfl

theorem caught (home form b thrown) :
    TryFlow.Execution .undef (TryFlow.raise thrown) (some (catchHandler home form b)) none
      (initialized home form)
      (.normal (some .undef),published home (initialized home form) b) := by
  have ran := TryFlow.caught (V := V) (body := TryFlow.raise thrown)
    (s := initialized home form) (u := .undef) rfl (handler_publishes home form b thrown)
  cases form <;> exact ran

theorem recognizable {s : State} {x b} (ok : AnnexEval.invoke s x = some b) :
    AnnexEval.evaluate s x .functionType = some (str "function") := by
  cases x with
  | object id =>
    rw [AnnexEval.invoke] at ok
    cases r : s.functions.role id <;> rw [r] at ok <;> try cases ok
    all_goals
      rw [AnnexEval.evaluate,r]
      rfl
  | _ => cases ok

end JsProof.Test262.AnnexBinding

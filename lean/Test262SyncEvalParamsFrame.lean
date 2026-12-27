import Test262SyncEvalParamsSyntax

/-!
Both explicit orderings reserve arguments before p is evaluated. Lexical-this arrows skip the implicit arguments object even with a parameter expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.SyncEvalParams
open AsyncEvalParams (Frame)

def Arrow.names (a : Arrow) : List String :=
  let q := if a.captures then ["q"] else []
  match a.position with
  | .before => ["arguments","p"] ++ q
  | .after => "p" :: q ++ ["arguments"]
  | .absent => "p" :: q

def Arrow.frame (a : Arrow) : Frame :=
  let slots := AsyncEvalParams.reserve a.names
  if a.position == .before then AsyncEvalParams.assignSlot "arguments" slots else slots

def Target.frame : Target → Frame
  | .ordinary f => f.frame
  | .arrow a => a.frame

def Target.interval (f : Target) : ScopeEval.Interval := [[],f.frame.map Prod.fst]

def Target.place (f : Target) (n : AsyncEvalParams.Inner.Name) :=
  ScopeEval.instantiate false f.interval n.spelling

theorem Target.instantiated (f : Target) (n : AsyncEvalParams.Inner.Name) :
    ScopeEval.Instantiated false f.interval n.spelling (f.place n) :=
  ScopeEval.instantiated ..

theorem Target.conflict_iff (f : Target) (n : AsyncEvalParams.Inner.Name) :
    f.place n = .syntaxError ↔ ScopeEval.Clash n.spelling f.interval := by
  unfold place ScopeEval.instantiate
  have eq : ScopeEval.clashes n.spelling f.interval = true ↔
      ScopeEval.Clash n.spelling f.interval := ScopeEval.clash_iff
  rw [← eq]
  cases ScopeEval.clashes n.spelling f.interval <;> decide

theorem Arrow.slot (a : Arrow) :
    AsyncEvalParams.lookup "arguments" a.frame =
      (if a.position == .absent then none else some a.position.origin) ∧
    AsyncEvalParams.lookup "p" a.frame = some .uninitialized ∧
    AsyncEvalParams.lookup "q" a.frame =
      (if a.captures then some .uninitialized else none) := by
  rcases a with ⟨pos,_,save⟩
  cases pos <;> cases save <;> exact ⟨rfl,rfl,rfl⟩

theorem Arrow.arguments (a : Arrow) :
    (Target.arrow a).place .arguments =
      if a.position == .absent then .caller else .syntaxError := by
  rcases a with ⟨pos,_,save⟩
  cases pos <;> cases save <;> rfl

theorem ordinary_arguments (f : AsyncEvalParams.Function) :
    (Target.ordinary f).place .arguments = .syntaxError :=
  AsyncEvalParams.argument_conflict f

theorem Target.parameter (f : Target) : f.place .parameter = .syntaxError := by
  cases f with
  | ordinary f => exact AsyncEvalParams.parameter_conflict f
  | arrow a =>
    rcases a with ⟨pos,_,save⟩
    cases pos <;> cases save <;> rfl

theorem Target.fresh (f : Target) : f.place .localVar = .caller := by
  cases f with
  | ordinary f => exact AsyncEvalParams.fresh_name f
  | arrow a =>
    rcases a with ⟨pos,_,save⟩
    cases pos <;> cases save <;> rfl

theorem Target.not_isolated (f : Target) (n : AsyncEvalParams.Inner.Name) :
    f.place n ≠ .isolated := by
  unfold place ScopeEval.instantiate
  cases ScopeEval.clashes n.spelling f.interval <;> decide

end JsProof.Test262.SyncEvalParams

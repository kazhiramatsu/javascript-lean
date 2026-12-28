import Test262AnnexConflictScope

/-!
Execute the actual surrounding construct. Empty iterators do not justify entry. The ordinary object enumerates key, the array yields 0 then reports done, a break exits the first counted iteration, and destructuring the thrown empty object reads an absent property using the original receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexConflict
open AnnexEval (State V Form)
open GeneratorMeta (key num str ascii repack)
open Objects.ForIn (Walk still start sound)
open ForOf.Sparse (Pull realm)

def object : Objects.Heap Unit :=
  ⟨[{prototype := some 1,properties := [(key "key",.fresh (num 0))]},{}],()⟩

theorem singleton : Walk still object (Objects.ForIn.start 0) [ascii "key"] object :=
  sound (fuel := 8) rfl

def list := AnnexCatch.array (num 0)

def loop (form : Form) : TryLoop.Loop State V where
  test _ := some true
  body s := do
    let t ← lexicalBody .counted form s
    pure (.stop none (AnnexEval.blockValue form),t)
  update := some

theorem stopped (form s) :
    TryLoop.Trace (loop form) 1 true .undef s (.normal (some .undef),after s) :=
  by
    have hit : (loop form).body s =
        some (.stop none (AnnexEval.blockValue form),after s) :=
      repack (lexical_step ..) rfl
    have out := TryLoop.break_skips (m := loop form) (s := s) (pre := true)
      (v := .undef) rfl hit
    cases form <;> exact .done out

def handler (form : Form) : TryFlow.Handler State V := fun e s => do
  let .undef ← TryCatch.property (exposed s) e "f" | none
  let t ← lexicalBody .caught form s
  pure (.normal (AnnexEval.blockValue form),t)

theorem destructured (s) :
    TryCatch.property (exposed s) (.object 2) "f" = some Site.caught.binding := by
  cases h : s.locals.main <;> rfl

theorem caught (form s) :
    TryFlow.Execution .undef (TryFlow.raise (.object 2)) (some (handler form)) none
      s (.normal (some .undef),after s) :=
  by
    have ok : handler form (.object 2) s =
        some (.normal (AnnexEval.blockValue form),after s) :=
      repack (destructured s) (repack (lexical_step ..) rfl)
    have flow := TryFlow.caught (V := Objects.Value) (body := TryFlow.raise (.object 2)) (u := .undef)
      (s := s) rfl ok
    cases form <;> exact flow

inductive ScopeExecution (form : Form) (s : State) : Site → State → Prop where
  | block : lexicalBody (.block n) form s = some t → ScopeExecution form s (.block n) t
  | enumeration : Walk still object (Objects.ForIn.start 0) [ascii "key"] object →
      lexicalBody .enumeration form s = some t → ScopeExecution form s .enumeration t
  | iteration : Pull .direct list 0 (.value Site.iteration.binding,realm list) →
      lexicalBody .iteration form s = some t →
      Pull .direct list 1 (.done,realm list) → ScopeExecution form s .iteration t
  | counted : TryLoop.Trace (loop form) 1 true .undef s (.normal (some .undef),t) →
      ScopeExecution form s .counted t
  | selection : lexicalBody .selection form s = some t → ScopeExecution form s .selection t
  | caught : TryFlow.Execution .undef (TryFlow.raise (.object 2)) (some (handler form)) none
      s (.normal (some .undef),t) → ScopeExecution form s .caught t

theorem reached (site form s) : ScopeExecution form s site (after s) := by
  cases site with
  | block => exact .block (lexical_step ..)
  | enumeration => exact .enumeration singleton (lexical_step ..)
  | iteration =>
    obtain ⟨element,done⟩ := AnnexCatch.pulled (num 0)
    exact .iteration element (lexical_step ..) done
  | counted => exact .counted (stopped ..)
  | selection => exact .selection (lexical_step ..)
  | caught => exact .caught (caught ..)

theorem ScopeExecution.final {form s t site} (ran : ScopeExecution form s site t) :
    t = after s := by
  cases ran with
  | block ok | selection ok | enumeration _ ok | iteration _ ok _ =>
    exact Option.some.inj (ok.symm.trans (lexical_step ..))
  | counted ok => exact congrArg Prod.snd (ok.deterministic (stopped ..)).2
  | caught ok => exact congrArg Prod.snd (ok.deterministic (AnnexConflict.caught ..))

end JsProof.Test262.AnnexConflict

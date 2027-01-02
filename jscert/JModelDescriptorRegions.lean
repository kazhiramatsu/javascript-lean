import JModelDescriptorSearch

/-!
Connect the descriptor operation VM to control blocks. Callback
directives strengthen strictness locally. Catching a TypeError preserves
the receiver and any earlier writes as the handler's entry state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.DescriptorControl
open Test262 Test262.Descriptors
open DescriptorScripts (V Store Action Statement)
open Flow (Runs)
variable {sys : Descriptors.Runtime} {h t u : Store} {strict helper range : Bool}
  {a : DescriptorScripts.Action} {actions prior tail : List DescriptorScripts.Action}
  {src : String}

open DescriptorFlow (Block)
variable {b : Block} {xs ys : List Block}

def entry (strict helper : Bool) : Block → Code Unit
  | .plain s => checked strict helper s
  | .failIf e => checked strict helper (.check (.negative e))
  | .invoke range directive actions => untilThrow (strict || directive) range actions
  | .loop q => search q
  | .guarded a post => follow (untilThrow strict false [a]) (compile strict helper post)

theorem entry_iff :
    Runs sys (entry strict helper b) h () t ↔ DescriptorFlow.Applies strict helper h b t := by
  cases b with
  | plain | failIf => exact checked_iff
  | invoke => exact first_iff
  | loop => exact search_iff
  | guarded a post =>
    rw [entry,follow_iff,← DescriptorFlow.step_iff,DescriptorFlow.step,DescriptorFlow.handler,
      Option.bind_eq_bind,Objects.Assign.bind_some_iff]
    exact exists_congr fun _ => and_congr
      (first_iff.trans DescriptorFlow.callback_iff.symm)
      (sequence_iff.trans DescriptorScripts.run_iff.symm)

def regions (strict helper : Bool) := Flow.Series.compile (entry strict helper)

theorem regions_iff :
    Runs sys (regions strict helper xs) h () t ↔ DescriptorFlow.Executes strict helper h xs t := by
  constructor
  · induction xs generalizing h with
    | nil => intro ran; cases Flow.Series.empty.mp ran; exact .empty
    | cons x xs ih =>
      intro ran
      obtain ⟨_,one,more⟩ := Flow.Series.cons.mp ran
      exact .cons (entry_iff.mp one) (ih more)
  · intro ran
    induction ran with
    | empty => exact .done
    | cons one _ ih => exact Flow.Series.cons.mpr ⟨_,entry_iff.mpr one,ih⟩

theorem split_regions :
    Runs sys (regions strict helper (xs ++ ys)) h () t ↔
      ∃ mid, Runs sys (regions strict helper xs) h () mid ∧
        Runs sys (regions strict helper ys) mid () t := Flow.Series.append

theorem handler_entry {post : List Statement} :
    Runs sys (regions strict helper (xs ++ .guarded a post :: ys)) h () t ↔
      ∃ start caught last, Runs sys (regions strict helper xs) h () start ∧
        Runs sys (action strict a) start .typeError caught ∧ caught.extra.invalid = false ∧
        Runs sys (compile strict helper post) caught () last ∧
        Runs sys (regions strict helper ys) last () t := by
  rw [split_regions]
  constructor
  · rintro ⟨start,init,more⟩
    obtain ⟨last,one,tail⟩ := Flow.Series.cons.mp more
    obtain ⟨caught,failed,valid,handled⟩ := entry_iff.mp one
    exact ⟨start,caught,last,init,action_iff.mpr failed,valid,sequence_iff.mpr handled,tail⟩
  · rintro ⟨start,caught,last,init,failed,valid,handled,tail⟩
    exact ⟨start,init,Flow.Series.cons.mpr ⟨last,entry_iff.mpr
      ⟨caught,action_iff.mp failed,valid,sequence_iff.mp handled⟩,tail⟩⟩

end JsProof.JSCert.Registered.DescriptorControl

import JModelDescriptorStop

/-!
Model the catch body as three phases. Its first statement sees the
state left by the failing action. Recording the type test can only
update an existing binding. It preserves all property descriptors.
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

open DescriptorRecovery (Handler Recorded Recovered Block)

def note : Option String → Code Unit
  | none => .done ()
  | some name => supply (fun s => DescriptorScripts.lookup s name) fun _ =>
    commit fun s => DescriptorScripts.bindName s name (DescriptorScripts.boolean true)

theorem note_iff {name : Option String} :
    Runs sys (note name) h () t ↔ Recorded h name t := by
  cases name with
  | none => exact Runs.done_iff.trans (and_iff_right rfl)
  | some n =>
    rw [note,supply_iff,Recorded]
    exact exists_congr fun _ => and_congr Iff.rfl commit_iff

theorem note_preserves {name : Option String} (ran : Runs sys (note name) h () t) :
    t.nodes = h.nodes := (note_iff.mp ran).no_heap_write

def handler (strict helper : Bool) (c : Handler) : Code Unit :=
  follow (compile strict helper c.before)
    (follow (note c.record) (compile strict helper c.after))

def recover (strict helper : Bool) (actions : List DescriptorScripts.Action) (c : Handler) :
    Code Unit := follow (untilThrow strict false actions) (handler strict helper c)

theorem recover_iff {c : Handler} :
    Runs sys (recover strict helper actions c) h () t ↔ Recovered strict helper h actions c t := by
  rw [recover,follow_iff]
  constructor
  · rintro ⟨caught,failed,next⟩
    obtain ⟨p,before,more⟩ := follow_iff.mp next
    obtain ⟨q,record,after⟩ := follow_iff.mp more
    exact ⟨caught,p,q,stop_iff.mp failed,sequence_iff.mp before,note_iff.mp record,
      sequence_iff.mp after⟩
  · rintro ⟨caught,p,q,failed,before,record,after⟩
    exact ⟨caught,stop_iff.mpr failed,follow_iff.mpr ⟨p,sequence_iff.mpr before,
      follow_iff.mpr ⟨q,note_iff.mpr record,sequence_iff.mpr after⟩⟩⟩

def recoveryStep (strict helper : Bool) : Block → Code Unit
  | .plain s => checked strict helper s
  | .attempt xs c => recover strict helper xs c

theorem recovery_iff {b : Block} :
    Runs sys (recoveryStep strict helper b) h () t ↔ DescriptorRecovery.Applies strict helper h b t := by
  cases b with
  | plain => exact checked_iff
  | attempt => exact recover_iff

def blocks (strict helper : Bool) := Flow.Series.compile (recoveryStep strict helper)

theorem blocks_iff {xs : List Block} :
    Runs sys (blocks strict helper xs) h () t ↔ DescriptorRecovery.Sequence strict helper h xs t := by
  constructor
  · induction xs generalizing h with
    | nil => intro ran; cases Flow.Series.empty.mp ran; exact .done
    | cons x xs ih =>
      intro ran
      obtain ⟨_,one,more⟩ := Flow.Series.cons.mp ran
      exact .more (recovery_iff.mp one) (ih more)
  · intro seq
    induction seq with
    | done => exact .done
    | more first _ ih => exact Flow.Series.cons.mpr ⟨_,recovery_iff.mpr first,ih⟩

theorem cut {xs ys : List Block} :
    Runs sys (blocks strict helper (xs ++ ys)) h () t ↔
      ∃ mid, Runs sys (blocks strict helper xs) h () mid ∧
        Runs sys (blocks strict helper ys) mid () t := Flow.Series.append

end JsProof.JSCert.Registered.DescriptorControl

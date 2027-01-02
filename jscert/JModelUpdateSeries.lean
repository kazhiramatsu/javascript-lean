import JModelUpdateCommand
import FlowSeries

/-!
Separate declaration instantiation from ordinary execution. Both passes
carry the store through arbitrary script boundaries. No split resets a
cell that the first part of the file has already initialized.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.Postfix
open Test262 Test262.Update
open GeneratorMeta (V)
open ObjectBox (World State)
open Flow (Plan Runs System)
open Flow.ObjectEffect (normal normal_iff)
open Objects.Update (Operation)

variable {Q R : Type} {sys : System World Q R}
  {h t : World} {v : V}

variable {cs ds : List Command}

def bindName (c : Command) : Code Q R Unit :=
  .read fun h => .write (Update.prepare h c) (.done ())

theorem declared :
    Runs sys (Flow.Series.compile bindName cs) h () t ↔ cs.foldl Update.prepare h = t := by
  induction cs generalizing h with
  | nil => exact Flow.Series.empty
  | cons c cs ih =>
    rw [Flow.Series.cons,List.foldl_cons]
    constructor
    · rintro ⟨_,run,rest⟩
      rw [bindName,Runs.read_iff,Runs.write_iff,Runs.done_iff] at run
      obtain ⟨_,rfl⟩ := run
      exact ih.mp rest
    · intro eq
      exact ⟨_,.read (.write .done),ih.mpr eq⟩

theorem executed :
    Runs sys (Flow.Series.compile command cs) h () t ↔ Executed h cs t := by
  induction cs generalizing h with
  | nil =>
    constructor
    · intro ok
      cases ok
      exact .done
    · intro ok
      cases ok
      exact .done
  | cons c cs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,a,b⟩
      exact .next (step.mp a) (ih.mp b)
    · intro ok
      cases ok with
      | next first rest => exact ⟨_,step.mpr first,ih.mpr rest⟩

def scriptCode (cs : List Command) : Code Q R Unit :=
  (Flow.Series.compile bindName cs).bind fun _ => Flow.Series.compile command cs

theorem combined :
    Runs sys (scriptCode (cs ++ ds)) h () t ↔
      ∃ a b c, Runs sys (Flow.Series.compile bindName cs) h () a ∧
        Runs sys (Flow.Series.compile bindName ds) a () b ∧
        Runs sys (Flow.Series.compile command cs) b () c ∧
        Runs sys (Flow.Series.compile command ds) c () t := by
  rw [scriptCode,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,b,entry,body⟩
    obtain ⟨a,p,q⟩ := Flow.Series.append.mp entry
    obtain ⟨c,u,v⟩ := Flow.Series.append.mp body
    exact ⟨a,b,c,p,q,u,v⟩
  · rintro ⟨a,b,c,p,q,u,v⟩
    exact ⟨(),b,Flow.Series.append.mpr ⟨a,p,q⟩,Flow.Series.append.mpr ⟨c,u,v⟩⟩

end JsProof.JSCert.Registered.Postfix

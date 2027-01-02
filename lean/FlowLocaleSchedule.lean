import FlowLocaleCount
import ObjectTypedLocale

/-! Supply Invoke and ToString separately, with the same receiver and
argument list at each invocation. The typed entry snapshots its internal
length and never enters a user-supplied length getter. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.LocaleSchedule
open Objects (Heap)
open Values (Text)
open Objects.ArrayJoin (Visits)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
  {h t : Heap S} {acc sep : Text} {out : Objects.Completion Text}
  {p : Objects.ArrayJoin.Plan} {k work fuel : Nat}
open Objects.TypedArrays (Witness)
open Objects.TypedArrays.Locale (Ops Ran)
open ObjectEffect (Code next chain)
variable {w : Witness} {args : List Objects.Value}

structure Methods (S Q R : Type) where
  base : IndexSearch.Methods S Q R
  invoke : Objects.Value → List Objects.Value → Code S Q R Objects.Value
  text : Objects.Value → Code S Q R Text

structure Models (sys : System (Heap S) Q R) (m : Methods S Q R) (ops : Ops S) : Prop where
  base : IndexSearch.Models sys m.base ops.base
  invoke : ∀ v args, Implements sys (m.invoke v args) (fun h => ops.invoke h v args)
  text : ∀ v, Implements sys (m.text v) (fun h => ops.text h v)

variable {m : Methods S Q R} {ops : Ops S}

def adapt (m : Methods S Q R) (args : List Objects.Value) : JoinSchedule.Methods S Q R :=
  ⟨m.base,fun v => next (m.invoke v args) m.text⟩

theorem adapted (ok : Models sys m ops) (args : List Objects.Value) :
    JoinSchedule.Models sys (adapt m args) (ops.adapt args) :=
  ⟨ok.base,fun v => chain (ok.invoke v args) ok.text⟩

def typed (m : Methods S Q R) (w : Witness) (sep : Text) (args : List Objects.Value) :
    Counted S Q R :=
  match w.length with
  | none => .done (.typeError,0)
  | some n => scan (adapt m args) ⟨w.id,n,sep⟩ 0 [] n

theorem typed_iff (ok : Models sys m ops) :
    Runs sys (typed m w sep args) h (out,work) t ↔ Ran ops w h sep args (out,t) work := by
  constructor
  · intro run
    cases len : w.length with
    | none => rw [typed,len] at run; cases run; exact .invalid len
    | some n =>
      rw [typed,len] at run
      exact .valid len (observed (adapted ok args) run)
  · intro ran
    cases ran with
    | invalid len => rw [typed,len]; exact .done
    | valid len steps =>
      rw [typed,len]
      exact realize (adapted ok args) steps steps.bound

theorem trace {e : Expansion (Heap S) Q R} (ok : Models (plain e) m ops) :
    VM.Trace e (VM.start (typed m w sep args) h) (VM.start (.done (out,work)) t) ↔
      Ran ops w h sep args (out,t) work := VM.execution_iff.trans (typed_iff ok)

theorem unused {e : Expansion (Heap S) Q R} (methods : Methods S Q R) :
    VM.Trace e (VM.start (typed methods w sep args) h)
      (VM.start (.done (.normal [],0)) h) ↔ w.length = some 0 := by
  rw [VM.execution_iff,typed]
  cases size : w.length with
  | none => constructor <;> intro no <;> cases no
  | some n =>
    cases n with
    | zero => exact ⟨fun _ => rfl,fun _ => .done⟩
    | succ n =>
      dsimp only
      rw [scan,ite_eq_left (Nat.succ_pos n),Runs.bind_iff]
      constructor
      · rintro ⟨res,_,_,stop⟩
        cases res with
        | typeError | throwValue => cases stop
        | normal =>
          obtain ⟨_,_,eq⟩ := tick_iff.mp stop
          cases eq
      · intro no; cases no

end JsProof.Flow.LocaleSchedule

import JModelAsyncDriver
import Test262AsyncYieldIdentifier

/-!
Sloppy identifier scripts can observe the same generator either by
direct calls or through the promise queue. Both clients expose the
resulting cursor and every reply, including a final suspended yield.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.YieldName
open Test262 AsyncMachine Flow.Linear
open AsyncYieldIdentifier (Request Reply Cursor pull drive compareSync)

def request (a : Request) : Code Cursor Reply :=
  Flow.Plan.action (fun c => (pull c a).map Prod.swap) "unexpected generator request"

theorem request_iff {a : Request} {s t : Cursor} {r : Reply} :
    Ends (request a) s r t ↔ pull s a = some (t,r) := by
  rw [request,action_iff]
  cases pull s a with
  | none => constructor <;> intro bad <;> cases bad
  | some p => cases p; constructor <;> intro h <;> cases h <;> rfl

def requests (xs : List Request) := Flow.Events.compile request xs

variable {s t : Cursor} {xs ys : List Request} {seen : List Reply}

theorem run_iff (before : List Reply) :
    drive s before xs = some (t,seen) ↔
      ∃ rs, Ends (requests xs) s rs t ∧ seen = before ++ rs := by
  induction xs generalizing s before with
  | nil =>
    rw [drive]
    constructor
    · intro h
      cases h
      exact ⟨[],relation.mpr .done,(List.append_nil _).symm⟩
    · rintro ⟨rs,done,rfl⟩
      cases relation.mp done
      rw [List.append_nil]
  | cons a xs ih =>
    constructor
    · intro h
      rw [drive] at h
      obtain ⟨⟨c,r⟩,first,tail⟩ := AsyncEdge.bind_some h
      obtain ⟨rs,more,rfl⟩ := (ih (s:=c) (before ++ [r])).mp tail
      refine ⟨r::rs,relation.mpr (Flow.Events.cons.mpr
        ⟨_,_,_,relation.mp (request_iff.mpr first),relation.mp more,rfl⟩),?_⟩
      rw [List.append_assoc]
      rfl
    · rintro ⟨rs,ran,rfl⟩
      obtain ⟨r,c,more,first,tail,rfl⟩ := Flow.Events.cons.mp (relation.mp ran)
      rw [AsyncYieldIdentifier.drive_cons (request_iff.mp (relation.mpr first))]
      exact (ih _).mpr ⟨more,relation.mpr tail,(List.append_assoc before [r] more).symm⟩

theorem append : Ends (requests (xs ++ ys)) s seen t ↔
    ∃ a v b, Ends (requests xs) s a v ∧ Ends (requests ys) v b t ∧ seen = a ++ b :=
  Flow.Events.trace_append

variable {W : Type} {w : W} {p : AsyncYieldIdentifier.Program}

def immediate (w : W) (p : AsyncYieldIdentifier.Program) :=
  Ends (Cell.right.embed (requests p.body.inputs)) (w,p.body.initial) p.body.outputs
    (w,p.body.final) ∧ compareSync p p.body.final p.body.outputs = true ∧ p.calls = 1

theorem immediate_iff : immediate w p ↔ AsyncYieldIdentifier.Observed p := by
  rw [immediate,preserved,and_iff_right rfl]
  constructor
  · rintro ⟨ran,check,_⟩
    exact ⟨_,_,(run_iff []).mpr ⟨_,ran,rfl⟩,check⟩
  · intro h
    obtain ⟨rs,ok,eq⟩ := (run_iff []).mp (AsyncYieldIdentifier.complete p.body)
    change p.body.outputs = rs at eq
    subst rs
    exact ⟨ok,AsyncYieldIdentifier.observation h⟩

def asynchronous (w : W) (p : AsyncYieldIdentifier.Program) :=
  ∃ s js t, AsyncDriver.Path w (AsyncYieldIdentifier.driver p) s js t ∧
    s.data.here.count = 1 ∧ p.calls = 1 ∧
    t.data.here = p.body.final ∧ t.data.emitted = p.body.outputs ∧
    js.map AsyncYieldIdentifier.mark = AsyncYieldIdentifier.order p.body ∧
    t.data.done = [AsyncYieldIdentifier.undef] ∧ t.data.accepted = AsyncYieldIdentifier.clients p.body ∧
    t.tasks.queue = [] ∧ t.tasks.unhandled = []

theorem asynchronous_iff : asynchronous w p ↔ (AsyncYieldIdentifier.driver p).Passes := by
  constructor
  · rintro ⟨_,_,_,ran,_⟩
    exact ⟨_,_,_,AsyncDriver.path_iff.mp ran⟩
  · rintro ⟨s,js,t,run⟩
    obtain ⟨_,start⟩ := (AsyncEdge.sent run.start).1
    obtain ⟨count,calls⟩ := AsyncYieldIdentifier.launch_count (p:=p) start
    exact ⟨s,js,t,AsyncDriver.path_iff.mpr run,count,calls,AsyncYieldIdentifier.execution run⟩

theorem file {Q R : Type} {sys : Flow.System W Q R} {asyn : Bool} {src : String} :
    AsyncYieldIdentifier.Pass asyn src ↔
      Accepted sys w AsyncYieldIdentifier.lexAll AsyncYieldIdentifier.parse false src
        (fun p => p.asynchronous = asyn ∧ (if asyn then asynchronous w p else immediate w p)) := by
  rw [accepted_iff]
  refine exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  cases asyn
  · exact immediate_iff.symm
  · exact asynchronous_iff.symm

end JsProof.JSCert.Registered.YieldName

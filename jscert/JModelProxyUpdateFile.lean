import JModelProxyUpdateEffects
import Test262ProxyUpdate

/-! Every syntactic assignment has a route, its selected endpoint,
and the exact residual heap on which the script continues. The false
internal bit in a strict assignment is translated on that same heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyChange
open Objects (Heap ObjectId Key Outcome Descriptor)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff)
open Flow.ObjectEffect (lift atomic)
open Test262.GeneratorMeta (num key)
open Test262.ProxyForward (inert trapId targetId handlerId)
open Test262.ProxyQuery (setterId)
open Test262.ProxyUpdate (Section Model Memory Origin Observation Action View view ops Step)
open ProxyTransit (V Code named)
open ProxyCommit (Methods Models Stage stage Command expect)
open TransferVM (Walk)
variable {h u t : Heap Memory} {s : Section} {w : View} {k : Key} {v : V}
  {o : Origin} {a : Action} {want : Observation} {xs ys : List Action}

def Visit (s : Section) (h : Heap Memory) (o : Origin) (k : Key) (v : V)
    (want : Observation) (t : Heap Memory) :=
  Arrived (view s h o) k v want t ∧
    match want with
    | .normal => Objects.strictResult v (.normal want.status,t) = (.normal v,t)
    | .strictError => Objects.strictResult v (.normal want.status,t) = (.typeError,t)
    | .reflect b => want.status = b

theorem visit :
    Runs machine (assign s o k v want) h () t ↔ Visit s h o k v want t := by
  rw [assign,Runs.read_iff,Runs.write_iff,arrived (picked s h o)]
  exact ⟨fun hit => ⟨hit,by cases want <;> rfl⟩,fun hit => hit.1⟩

theorem occurrence :
    Walk (action s) h (xs ++ .assign o k v want :: ys) t ↔
      ∃ a b, Walk (action s) h xs a ∧ Visit s a o k v want b ∧ Walk (action s) b ys t := by
  rw [TransferVM.splice,action]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_left fun _ => visit

def Completed (s : Section) := ∃ t,
  Walk (action s) s.initial s.actions t ∧
  ∀ xs o k v want ys, s.actions = xs ++ .assign o k v want :: ys →
    ∃ a b, Walk (action s) s.initial xs a ∧ Visit s a o k v want b ∧ Walk (action s) b ys t

theorem completed (s : Section) :
    Test262.ProxyUpdate.Trace s s.initial s.actions ↔ Completed s := by
  rw [started]
  constructor
  · rintro ⟨t,tr⟩
    exact ⟨t,tr,fun _ _ _ _ _ _ eq => occurrence.mp (eq ▸ tr)⟩
  · exact fun ⟨t,tr,_⟩ => ⟨t,tr⟩

def Checked (arrays : Bool) (p : Test262.ProxyUpdate.Program) :=
  Test262.ProxyUpdate.Program.arrays p = arrays ∧ ∀ s ∈ p, Completed s

theorem checked (arrays p) : Test262.ProxyUpdate.Passed arrays p ↔ Checked arrays p :=
  ⟨fun h => ⟨h.1,fun s hs => (completed s).mp (h.2 s hs)⟩,
   fun h => ⟨h.1,fun s hs => (completed s).mpr (h.2 s hs)⟩⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {first : W}
    {src : String} {strict arrays : Bool} :
    Test262.ProxyUpdate.Pass arrays strict src ↔ Accepted sys first Test262.ProxyUpdate.lexAll
      Test262.ProxyUpdate.parse strict src (Checked arrays) :=
  Series.file (checked arrays)

end JsProof.JSCert.Registered.ProxyChange

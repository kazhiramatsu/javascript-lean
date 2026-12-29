import Test262GeneratorControlFlow
import ObjectGeneratorValidate

/-!
ECMA-262 (2025) §§15.5, 27.5.3. A continuation yields the actual
iterator result object. Yield-star forwards the identity of the inner
result, while ordinary yield first creates a fresh result. Only the
unobserved value passed to the first next may be erased.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.GeneratorPause
open Objects
open GeneratorControl (V Flow Host Trace Receipt drive drive_sound trace_iff)
open Generator (Resumed)

inductive Stage (χ : Type) where
  | start (body : Flow χ)
  | paused (resume : YieldDelegate.Request → Flow χ)
  | closed

structure State (χ S : Type) where
  phase : Stage χ
  store : S

variable {χ S : Type}

def Stage.status : Stage χ → Generator.Phase
  | .start .. => .suspendedStart
  | .paused .. => .suspendedYield
  | .closed => .completed

def Stage.continueWith (input : V) : Stage χ → Flow χ
  | .start body => body
  | .paused k => k ⟨.next,input⟩
  | .closed => .stop .normal

abbrev Make (S : Type) := S → V → Bool → ObjectId × S
abbrev Reply (χ S : Type) := Objects.Completion ObjectId × State χ S

def complete (make : Make S) (h : S) (v : V) : Reply χ S :=
  let (i,t) := make h v true
  (.normal i,⟨.closed,t⟩)

def receive (make : Make S) (r : Receipt χ S) : Option (Reply χ S) :=
  match r.outcome with
  | .suspended (.object id) k => some (.normal id,⟨.paused k,r.state⟩)
  | .suspended _ _ => none
  | .stopped .normal => some (complete make r.state .undef)
  | .stopped (.returned v) => some (complete make r.state v)
  | .stopped (.thrown e) => some (.throwValue e,⟨.closed,r.state⟩)

def invoke (host : Host χ S) (make : Make S) (s : State χ S) (input : V) :=
  (drive host (s.phase.continueWith input) s.store).bind (receive make)

def ops (host : Host χ S) (make : Make S) (input : V) (id : Nat) :
    Generator.Steps Unit Unit (State χ S) Nat where
  slot s i := if i = id then .present () s.phase.status () else .noState
  start s _ := invoke host make s input
  done s _ := some (complete make s.store .undef)

def Observed (host : Host χ S) (make : Make S) (s : State χ S) (input : V) (out : Reply χ S) :=
  ∃ r, Trace host (s.phase.continueWith input) s.store r ∧ receive make r = some out

variable {host : Host χ S} {make : Make S} {s : State χ S} {input : V} {out : Reply χ S}

theorem observed_iff : invoke host make s input = some out ↔ Observed host make s input out := by
  constructor
  · intro ok
    obtain ⟨r,step,last⟩ := YieldDelegate.unpack ok
    exact ⟨_,drive_sound step,last⟩
  · rintro ⟨_,step,last⟩
    rw [invoke,step.run]
    exact last

theorem exact_resume (host : Host χ S) (make : Make S) (s : State χ S) (input : V) (id : Nat) :
    Generator.resume (ops host make input id) s () (.object id) = invoke host make s input := by
  obtain ⟨phase,h⟩ := s
  cases phase <;> simp only [Generator.resume,ops,Generator.validate,ite_true] <;> rfl

theorem resumed_iff (id : Nat) :
    Resumed (ops host make input id) s () (.object id) out ↔ Observed host make s input out := by
  rw [← Generator.resume_iff,exact_resume,observed_iff]

theorem ignored (host : Host χ S) (make : Make S) (body : Flow χ) (h : S) (a b : V) :
    invoke host make ⟨.start body,h⟩ a = invoke host make ⟨.start body,h⟩ b := rfl

theorem closed (host : Host χ S) (make : Make S) (h : S) (x : V) :
    invoke host make ⟨.closed,h⟩ x = some (complete make h .undef) := rfl

theorem forwarded (host : Host χ S) (make : Make S) (h : S) (x : V) (i : Nat) (k) :
    Observed host make ⟨.start (.pause (.object i) k),h⟩ x
      (.normal i,⟨.paused k,h⟩) := ⟨_,.pause,rfl⟩

theorem Observed.unique {other : Reply χ S} (a : Observed host make s input out)
    (b : Observed host make s input other) : out = other :=
  Option.some.inj ((observed_iff.mpr a).symm.trans (observed_iff.mpr b))

end JsProof.Test262.GeneratorPause

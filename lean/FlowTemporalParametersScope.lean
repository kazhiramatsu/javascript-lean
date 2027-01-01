import Test262TemporalParameters
import FlowTemporalWalkValues

/-!
Run environment operations as successive values in the same VM that
threads the heap. These small rules work for an arbitrary declaration
goal and for intermediate environments, including failure on a missing
binding or a repeated declaration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalParametersComposition
open Objects Objects.Temporal TemporalParameters
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalHelpers (Helper)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalNewRequired (Home)
open TemporalRelations (Pending)
open TopLevel (Goal Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S A B : Type} {sys : Machine S} {w u t : World S} {e b c : Env} {s : Seed}
  {g : Goal} {h : Helper} {r : Realm} {err : TypeErrorInfo} {strict : Bool}
  {v : Payload} {i j : ObjectId} {x : Row} {k : Key} {ks : List Key} {a : V} {vs : List V}
  {xs ys : List Row} {p : TemporalParameters.Program} {global : Object} {terms : Terms}


def pick (value : Option A) : Code S A :=
  match value with
  | none => .blocked "Temporal parameter operation failed"
  | some x => .done x

theorem pick_iff {value : Option A} {result : A} :
    Runs sys (pick value) w result t ↔ value = some result ∧ w = t := by
  cases value with
  | none => exact ⟨(fun bad => by cases bad),fun ⟨bad,_⟩ => by cases bad⟩
  | some a => rw [pick,Runs.done_iff,Option.some.injEq]

theorem inspected_step {f : Code S A} {next : A → Code S B} {z : B} {P : World S → A → Prop}
    (reads : ∀ {w t a}, Runs sys f w a t ↔ P w a ∧ w = t) :
    Runs sys (f.bind next) w z t ↔ ∃ a, P w a ∧ Runs sys (next a) w z t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨a,_,got,tail⟩
    obtain ⟨yes,rfl⟩ := reads.mp got
    exact ⟨a,yes,tail⟩
  · exact fun ⟨a,yes,tail⟩ => ⟨a,_,reads.mpr ⟨yes,rfl⟩,tail⟩

theorem inspected_unit {f : Code S Unit} {next : Code S B} {z : B} {P : World S → Prop}
    (reads : ∀ {w t}, Runs sys f w () t ↔ P w ∧ w = t) :
    Runs sys (seq f next) w z t ↔ P w ∧ Runs sys next w z t := by
  rw [seq_iff]
  constructor
  · rintro ⟨_,got,tail⟩
    obtain ⟨yes,rfl⟩ := reads.mp got
    exact ⟨yes,tail⟩
  · exact fun ⟨yes,tail⟩ => ⟨_,reads.mpr ⟨yes,rfl⟩,tail⟩

def declare (g : Goal) (writable : Bool) : Env → List Key → Code S Env
  | e, [] => .done e
  | e, k :: ks => (pick (e.declare g k (TemporalRelations.kind writable))).bind fun next =>
      declare g writable next ks

theorem declare_iff {writable : Bool} :
    Runs sys (declare g writable e ks) w b t ↔
      TemporalRelations.Declare g writable e ks b ∧ w = t := by
  induction ks generalizing e with
  | nil =>
    constructor
    · intro run; cases run; exact ⟨.done,rfl⟩
    · rintro ⟨ok,rfl⟩; cases ok; exact .done
  | cons k ks ih =>
    rw [declare,inspected_step pick_iff]
    constructor
    · rintro ⟨mid,head,rest⟩
      obtain ⟨tail,rfl⟩ := ih.mp rest
      exact ⟨.more head tail,rfl⟩
    · rintro ⟨ok,rfl⟩
      cases ok with
      | more head tail => exact ⟨_,head,ih.mpr ⟨tail,rfl⟩⟩

theorem declare_target {writable : Bool}
    (h : TemporalRelations.Declare g writable e ks b) : b.target = e.target := by
  induction h with
  | done => rfl
  | more first _ ih =>
    rw [ih]
    unfold Env.declare at first
    split at first
    · cases first
    · cases g <;> cases writable <;> cases first <;> rfl

end JsProof.Test262.TemporalParametersComposition

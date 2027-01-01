import FlowOwnCheckState

/-!
Apply data and accessor fields to ordinary objects. Allocate closures
in source order, including separate functions on the same key. Every
property change must satisfy the actual partial-descriptor algorithm.
A list of fields may be split at any point with the same heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.OwnCheckComposition
open Objects OwnCheck
open IntrinsicPlans (Code Machine system Trace seq seq_iff trace_iff ensure ensure_iff)
open GeneratorMeta (V flag unpack)
open Flow (Runs)
variable {A B : Type} {sys : Machine OwnCheck.Context} {s t u : State}
  {i : ObjectId} {k : Key} {v x : V} {name : String} {a : A} {b : B}
  {q : Query} {c : Command} {p : OwnCheck.Program} {cs ds : List Command}

open Objects.Properties (Fields Applied)
variable {d : Fields} {elt : OwnCheck.Element} {es fs : List OwnCheck.Element}

def install (i : ObjectId) (k : Key) (d : Fields) : Op Unit :=
  (fetch (fun s => ordinary s i)).bind fun o =>
    change fun s => do return s.setNode i (← Objects.Properties.define o k d)

theorem install_iff : Runs sys (install i k d) s () t ↔ define s i k d = some t := by
  rw [install,fetched]
  constructor
  · rintro ⟨obj,here,applied⟩
    have eq := changed.mp applied
    rw [define,here]
    exact eq
  · intro ok
    obtain ⟨obj,after,here,applied,rfl⟩ := define_applied ok
    refine ⟨_,here,changed.mpr ?_⟩
    rw [Objects.Properties.define_iff.mpr applied]
    rfl

theorem installed (ran : Trace (install i k d) s () t) :
    ∃ o after, ordinary s i = some o ∧ Applied o k d after ∧ t = s.setNode i after :=
  define_applied (install_iff.mp (trace_iff.mp ran))

def element (i : ObjectId) : OwnCheck.Element → Op Unit
  | .field k v =>
    (create (fun s => v.eval s)).bind fun x => install i k (.full (.fresh x))
  | .getter k code =>
    (create (fun s => newFunction s code)).bind fun g =>
      install i k {getter := some (some g),enumerable := some true,configurable := some true}
  | .setter k code =>
    (create (fun s => newFunction s code)).bind fun f =>
      install i k {setter := some (some f),enumerable := some true,configurable := some true}

theorem element_iff : Runs sys (element i elt) s () t ↔ elt.install s i = some t := by
  cases elt <;> rw [element,allocated,install_iff] <;> rfl

def record (i : ObjectId) : List OwnCheck.Element → Op Unit :=
  Flow.Series.compile (element i)

theorem record_iff : Runs sys (record i es) s () t ↔ build i s es = some t := by
  unfold record
  induction es generalizing s with
  | nil => rw [Flow.Series.empty,build,Option.some.injEq]
  | cons e es ih =>
    rw [Flow.Series.cons,build]
    constructor
    · rintro ⟨_,first,last⟩
      rw [element_iff.mp first]
      exact ih.mp last
    · intro built
      obtain ⟨_,head,tail⟩ := unpack built
      exact ⟨_,element_iff.mpr head,ih.mpr tail⟩

theorem record_append : Trace (record i (es ++ fs)) s () t ↔
    ∃ mid, Trace (record i es) s () mid ∧ Trace (record i fs) mid () t :=
  Flow.Series.trace_append

end JsProof.Test262.OwnCheckComposition

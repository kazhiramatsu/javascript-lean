import JModelYieldLiteralFrame

/-!
An explicit optional choice reproduces the weaker relation. The absent choice is the ordinary VM program. A choice can change only the four fields omitted by the regexp constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.LiteralClient
open Test262 Objects
open GeneratorMeta (V key flag)
open YieldLiteral (Memory Form)
open Flow (Runs)
open Flow.Linear (Code machine effect)
open Test262.RegExpContext (Literal Invoked)
open Test262.RegExpContext.ContextFlow (run_effect run_iff)
open Flow.Linear (projection lift_eq sequence)

open YieldLiteral (Examined)

structure Metadata where
  scope : StringFlags.Scope
  pattern : Option ObjectId
  iterator : ObjectId
  nextFn : ObjectId

def metadata (m : Memory) : Metadata := ⟨m.realm.scope,m.pattern,m.iterator,m.nextFn⟩

def patch (m : Memory) : Form → Option Metadata → Memory
  | .regexp .., some d =>
    {m with
      realm := {m.realm with scope := d.scope},
      pattern := d.pattern,iterator := d.iterator,nextFn := d.nextFn}
  | _, _ => m

def review (form : Form) (choice : Option Metadata) (v : V) : Code Memory V :=
  (examine form v).bind fun y => .read fun m => .write (patch m form choice) (.done y)

variable {m t : Memory} {form : Form} {v y : V} {choice : Option Metadata}

theorem review_iff : Runs machine (review form choice v) m y t ↔
    ∃ u, Runs machine (examine form v) m y u ∧ patch u form choice = t := by
  rw [review,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,h,last⟩
    rw [Runs.read_iff,Runs.write_iff] at last
    cases last
    exact ⟨_,h,rfl⟩
  · rintro ⟨_,h,rfl⟩
    exact ⟨_,_,h,.read (.write .done)⟩

theorem normal :
    Runs machine (review form none v) m y t ↔ Runs machine (examine form v) m y t := by
  have idem (z : Memory) : patch z form none = z := by cases form <;> rfl
  rw [review_iff]
  constructor
  · rintro ⟨u,h,eq⟩
    rw [idem] at eq
    exact eq ▸ h
  · intro h; exact ⟨t,h,idem t⟩

theorem choices : (∃ c, Runs machine (review form c v) m y t) ↔ Examined form m v y t := by
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨u,run,rfl⟩ := review_iff.mp h
    have ok := (executed_iff.mp run).1
    cases ok with
    | template => cases c <;> exact .template
    | test r f called a b k => cases c <;> exact .test r f called a b k
  · intro h
    cases h with
    | template => exact ⟨none,normal.mpr .done⟩
    | test r f called a b k =>
      refine ⟨some (metadata t),review_iff.mpr ⟨_,rebuild r f called,?_⟩⟩
      unfold metadata heap Flow.Linear.projection
      dsimp only [patch]
      rw [← a,← b,← k]

def paused (form : Form) (choice : Option Metadata) (v : V) : Task V :=
  Flow.Linear.Port.includeCode GeneratorNext.memory (review form choice v)

theorem paused_iff {s t : YieldLiteral.State} :
    Runs sys (paused form choice v) s y t ↔
      ∃ z, Runs machine (review form choice v) s.store y z ∧ t = ⟨s.phase,z⟩ := by
  rw [paused,Flow.Linear.Port.runs]
  exact exists_congr fun _ => and_congr Flow.Linear.runs_iff.symm Iff.rfl

end JsProof.JSCert.Registered.LiteralClient

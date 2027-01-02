import FlowClassRegExpFlagErase
import FlowPropertiesSteps
import Test262RegexpFlagProperty

/-! Separate the supplied value and writable tests from the live
    descriptor observation. A property of the getter and a property of
    RegExp.prototype have different holders and descriptor kinds. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegexpFlagProperty.FlagFlow
open Objects
open Values (Datum Text)
open Flow (Runs)
open Flow.Linear (machine effect sequence closed closed_iff)
open IntrinsicOwn (Part)
open StringFlags (prototype origin)
open Flow.Linear (inject inject_iff expectTrue Confirms)
open PropertyComposition (Invocation seq seq_iff)
variable {sys : Flow.System (Heap Unit) Invocation Unit}

def slot (id : ObjectId) (k : Key) (d : Descriptor) : Code Unit :=
  (property id k).bind fun found => expectTrue (decide (found = some d))

theorem slot_iff {h : Heap Unit} {id k o d t} (live : h.node id = some o) :
    Runs machine (slot id k d) h () t ↔ o.own k = some d ∧ h = t := by
  rw [slot,Runs.bind_iff]
  constructor
  · rintro ⟨found,u,head,last⟩
    obtain ⟨obj,node,rfl,rfl⟩ := property_iff.mp head
    cases Option.some.inj (node.symm.trans live)
    obtain ⟨ok,eq⟩ := (Confirms.test _ _).run.mp last
    exact ⟨of_decide_eq_true ok,eq.symm⟩
  rintro ⟨ok,rfl⟩
  exact ⟨_,_,property_iff.mpr ⟨o,live,rfl,rfl⟩,(Confirms.test _ _).run.mpr
    ⟨decide_eq_true ok,rfl⟩⟩

def guardThen (ok : Bool) (x : Code Unit) : Code Unit :=
  (expectTrue ok).bind fun _ => x

theorem guardThen_iff {ok x h t} :
    Runs machine (guardThen ok x) h () t ↔ ok = true ∧ Runs machine x h () t := by
  rw [guardThen,Runs.bind_iff]
  constructor
  · rintro ⟨_,s,first,rest⟩
    obtain ⟨hit,rfl⟩ := (Confirms.test _ _).run.mp first
    exact ⟨hit,rest⟩
  rintro ⟨hit,rest⟩
  exact ⟨(),h,(Confirms.test _ _).run.mpr ⟨hit,rfl⟩,rest⟩

def subject (p : Program) : Code Unit :=
  let s := p.site
  match p.focus with
  | .owner =>
    guardThen (decide (p.value = none)) <|
    guardThen (decide (p.writable = none)) <|
    slot prototype s.key (.accessor (some s.fn) none p.enumerable p.configurable)
  | .function k =>
    guardThen (decide (p.writable = some false)) <|
    guardThen (p.value.all (Harness.same (k.value s))) <|
    slot s.fn k.key (.data (.primitive (k.value s)) false p.enumerable p.configurable)

def Subject (p : Program) : Prop :=
  let s := p.site
  match p.focus with
  | .owner =>
    p.value = none ∧ p.writable = none ∧
      origin.own s.key = some (.accessor (some s.fn) none p.enumerable p.configurable)
  | .function k =>
    p.writable = some false ∧ (∀ v, p.value = some v → k.value s = v) ∧
      s.function.own k.key = some (.data (.primitive (k.value s)) false p.enumerable p.configurable)

theorem supplied_iff {v : Option Datum} {d} :
    v.all (Harness.same d) = true ↔ (∀ x, v = some x → d = x) := by
  cases v with
  | none => exact ⟨fun _ _ eq => (nomatch eq),fun _ => rfl⟩
  | some x =>
    change Harness.same d x = true ↔ _
    rw [Harness.same_iff]
    constructor
    · rintro rfl y eq
      exact Option.some.inj eq
    intro all
    exact all x rfl

theorem subject_iff {p t} :
    Runs machine (subject p) p.site.result () t ↔ Subject p ∧ p.site.result = t := by
  dsimp only [subject,Subject]
  cases p.focus with
  | owner =>
    rw [guardThen_iff,guardThen_iff,slot_iff (holder p.site),decide_eq_true_iff,
      decide_eq_true_iff,and_assoc,and_assoc]
  | function k =>
    rw [guardThen_iff,guardThen_iff,slot_iff (function p.site),decide_eq_true_iff,
      supplied_iff,and_assoc,and_assoc]

end JsProof.Test262.RegexpFlagProperty.FlagFlow

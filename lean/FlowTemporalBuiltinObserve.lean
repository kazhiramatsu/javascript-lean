import FlowTemporalPath
import Test262TemporalBuiltin

/-!
Observe an intrinsic's extensibility, prototype and final query. Each
ordinary observation is a separate plan and leaves the world unchanged.
The prototype check works for every boxing realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBuiltinComposition
open Objects Objects.Temporal TemporalBuiltin
open GeneratorMeta (V key flag)
open IntrinsicOwn (Reads)
open TemporalWorld
open Flow (Runs)

variable {S : Type} {sys : Machine S} {w t : World S} {h : Heap S} {strict b : Bool}
  {global o : Object} {root i j : ObjectId} {calls : IntrinsicType.Callability}
  {ids : Parents} {p : TemporalBuiltin.Program} {q : Query} {v : V}

def inspect (i : ObjectId) (test : Object → Bool) : Code S Unit :=
  .read fun w =>
    match w.heap.node i with
    | none => .blocked "missing Temporal built-in"
    | some o => ensure (test o)

theorem inspect_iff {test : Object → Bool} :
    Runs sys (inspect i test) w () t ↔
      (∃ obj, w.heap.node i = some obj ∧ test obj = true) ∧ w = t := by
  rw [inspect,Runs.read_iff]
  cases node : w.heap.node i with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨⟨_,bad,_⟩,_⟩; cases bad
  | some obj =>
    constructor
    · intro ran
      obtain ⟨ok,eq⟩ := ensure_iff.mp ran
      exact ⟨⟨_,rfl,ok⟩,eq⟩
    · rintro ⟨⟨_,eq,yes⟩,same⟩
      cases eq
      exact ensure_iff.mpr ⟨yes,same⟩

def extensible (i : ObjectId) (b : Bool) : Code S Unit :=
  inspect i fun obj => decide (obj.extensible = b)

def Extensible (h : Heap S) (i : ObjectId) (b : Bool) : Prop :=
  IntrinsicIntegrity.API.extensible.exec Integrity.ordinary h (.object i) =
    some (.normal (flag b),h)

theorem ext_iff : Extensible h i b ↔ ∃ obj, h.node i = some obj ∧ obj.extensible = b := by
  rw [Extensible,IntrinsicIntegrity.API.exec]
  dsimp only [Integrity.ordinary]
  cases node : h.node i with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,bad,_⟩; cases bad
  | some obj =>
    change some (Objects.Completion.normal (flag obj.extensible),h) = _ ↔ _
    constructor
    · intro yes
      unfold GeneratorMeta.flag at yes
      cases yes
      exact ⟨_,rfl,rfl⟩
    · rintro ⟨_,eq,rfl⟩
      cases eq
      rfl

theorem extensible_iff :
    Runs sys (extensible i b) w () t ↔ Extensible w.heap i b ∧ w = t := by
  rw [extensible,inspect_iff,ext_iff]
  exact and_congr_left fun _ =>
    exists_congr fun _ => and_congr Iff.rfl ⟨of_decide_eq_true,decide_eq_true⟩

def parent (i j : ObjectId) : Code S Unit :=
  inspect i fun obj => decide (obj.prototype = some j)

def Parent (h : Heap S) (i j : ObjectId) : Prop :=
  ∀ r, Lineage.objectGet r h (.object i) = some (.normal (.object j),h)

def defaultRealm : Boxing.Realm S := ⟨0,fun _ => none,fun s _ _ => s⟩

theorem parent_iff : Runs sys (parent i j) w () t ↔ Parent w.heap i j ∧ w = t := by
  rw [parent,inspect_iff]
  constructor
  · rintro ⟨⟨o,hit,eq⟩,rfl⟩
    refine ⟨fun r => ?_,rfl⟩
    rw [Lineage.object_agrees]
    exact Lineage.direct_iff.mpr ⟨o,hit,by rw [of_decide_eq_true eq]; rfl⟩
  · rintro ⟨ok,rfl⟩
    have got := ok defaultRealm
    rw [Lineage.object_agrees] at got
    obtain ⟨o,hit,eq⟩ := Lineage.direct_iff.mp got
    refine ⟨⟨o,hit,decide_eq_true ?_⟩,rfl⟩
    cases proto : o.prototype <;> rw [proto] at eq <;> cases eq
    rfl

def query (calls : IntrinsicType.Callability) (i : ObjectId) : Query → Code S Unit
  | .read => checkAt 2 i (key "prototype") .undef
  | .typeOf name =>
    (load i (key "prototype")).bind fun v =>
      ensure (decide (IntrinsicType.typeOf calls v = .primitive (.text name)))
  | .own b => inspect i fun obj => decide ((obj.own (key "prototype")).isSome = b)

theorem query_iff : Runs sys (query calls i q) w () t ↔ Last w.heap calls i q ∧ w = t := by
  cases q with
  | read => exact checkAt_iff
  | own =>
    rw [query,inspect_iff,Last]
    exact and_congr_left fun _ =>
      exists_congr fun _ => and_congr Iff.rfl ⟨of_decide_eq_true,decide_eq_true⟩
  | typeOf =>
    rw [query,Runs.bind_iff,Last]
    constructor
    · rintro ⟨v,_,got,seen⟩
      obtain ⟨read,rfl⟩ := load_iff.mp got
      obtain ⟨hit,eq⟩ := ensure_iff.mp seen
      exact ⟨⟨v,read,of_decide_eq_true hit⟩,eq⟩
    · rintro ⟨⟨_,read,eq⟩,rfl⟩
      exact ⟨_,_,loaded read,ensure_iff.mpr ⟨decide_eq_true eq,rfl⟩⟩

end JsProof.Test262.TemporalBuiltinComposition

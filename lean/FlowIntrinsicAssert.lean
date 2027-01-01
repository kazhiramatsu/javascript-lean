import FlowIntrinsicRead

/-!
Read descriptor.value before its separately parsed reference. Presence
observes the own descriptor map, while a bit, setter or getter-type
assertion observes a materialized value. No helper mutates the heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntrinsicPlans
open Objects IntrinsicOwn
open GeneratorMeta (V key flag ascii)
open Flow (Runs)
variable {S A B : Type} {h t u : Heap S} {i j gl proto : ObjectId}
  {k : Key} {v x : V} {o : Object} {d : Descriptor} {b : Bool}
  {p : IntrinsicOwn.Program} {site : Address} {a : Assertion}
  {callable : ObjectId → Prop} {xs ys : List Assertion}
variable {sys : Machine S}

def reference (site expected : Address) (i j : ObjectId) : Code S Unit :=
  seq (ensure (decide (site = expected))) <|
    (read j Part.value.key).bind fun v => equal i expected.key v

theorem reference_iff {expected : Address} :
    Runs sys (reference site expected i j) h () t ↔
    Assertion.Observed site callable h i j (.reference expected) ∧ h = t := by
  rw [reference,seq_iff,Assertion.Observed]
  constructor
  · rintro ⟨_,matchSite,run⟩
    obtain ⟨yes,rfl⟩ := ensure_iff.mp matchSite
    obtain ⟨v,_,left,right⟩ := Runs.bind_iff.mp run
    obtain ⟨held,rfl⟩ := read_iff.mp left
    obtain ⟨seen,eq⟩ := equal_iff.mp right
    exact ⟨⟨of_decide_eq_true yes,v,seen,held⟩,eq⟩
  · rintro ⟨⟨eq,_,held,seen⟩,state⟩
    exact ⟨_,ensure_iff.mpr ⟨decide_eq_true eq,rfl⟩,
      Runs.bind_iff.mpr ⟨_,_,read_iff.mpr ⟨seen,rfl⟩,equal_iff.mpr ⟨held,state⟩⟩⟩

def getterType (j : ObjectId) (text : Values.Text) : Code S Unit :=
  (read j Part.getter.key).bind fun
    | .object _ => ensure (decide (text = ascii "function"))
    | _ => .blocked "expected a getter identity"

theorem getter_iff {text : Values.Text} (result : h.node j = some (materialize proto d))
    (valid : WellFormed callable d) :
    Runs sys (getterType j text) h () t ↔
    Assertion.Observed site callable h i j (.getterType text) ∧ h = t := by
  rw [getterType,Runs.bind_iff,Assertion.Observed]
  constructor
  · rintro ⟨v,_,get,last⟩
    obtain ⟨seen,rfl⟩ := read_iff.mp get
    cases v with
    | primitive | symbol => cases last
    | object g =>
      obtain ⟨yes,eq⟩ := ensure_iff.mp last
      exact ⟨⟨g,seen,getter_callable result valid seen,of_decide_eq_true yes⟩,eq⟩
  · rintro ⟨⟨g,seen,_,eq⟩,state⟩
    exact ⟨.object g,_,read_iff.mpr ⟨seen,rfl⟩,ensure_iff.mpr ⟨decide_eq_true eq,state⟩⟩

def verify (site : Address) (i j : ObjectId) : Assertion → Code S Unit
  | .reference expected => reference site expected i j
  | .bit f b => equal j f.key (flag b)
  | .present f b => present j f.key b
  | .setter v => equal j Part.setter.key v
  | .getterType text => getterType j text

theorem verify_iff (result : h.node j = some (materialize proto d))
    (valid : WellFormed callable d) :
    Runs sys (verify site i j a) h () t ↔ a.Observed site callable h i j ∧ h = t := by
  cases a with
  | reference => exact reference_iff
  | bit | setter => exact equal_iff
  | present => exact present_iff
  | getterType => exact getter_iff result valid

def assertions (site : Address) (i j : ObjectId) (xs : List Assertion) : Code S Unit :=
  Flow.Series.compile (verify site i j) xs

theorem assertions_iff (result : h.node j = some (materialize proto d))
    (valid : WellFormed callable d) :
    Runs sys (assertions site i j xs) h () t ↔ Observed site callable h i j xs ∧ h = t := by
  induction xs with
  | nil =>
    rw [assertions,Flow.Series.empty]
    exact ⟨fun eq => ⟨.done,eq⟩,And.right⟩
  | cons a xs ih =>
    rw [assertions,Flow.Series.cons]
    constructor
    · rintro ⟨_,first,rest⟩
      obtain ⟨checked,rfl⟩ := (verify_iff result valid).mp first
      obtain ⟨tail,eq⟩ := ih.mp rest
      exact ⟨.next checked tail,eq⟩
    · rintro ⟨steps,eq⟩
      cases steps with
      | next first rest => exact ⟨_,(verify_iff result valid).mpr ⟨first,rfl⟩,ih.mpr ⟨rest,eq⟩⟩

theorem append :
    Trace (assertions site i j (xs ++ ys)) h () t ↔
    ∃ mid, Trace (assertions site i j xs) h () mid ∧ Trace (assertions site i j ys) mid () t :=
  Flow.Series.trace_append

theorem shared_heap (result : h.node j = some (materialize proto d))
    (valid : WellFormed callable d) :
    Trace (assertions site i j (xs ++ ys)) h () t ↔
    Trace (assertions site i j xs) h () h ∧ Trace (assertions site i j ys) h () t := by
  rw [append]
  constructor
  · rintro ⟨_,first,tail⟩
    cases ((assertions_iff result valid).mp (trace_iff.mp first)).2
    exact ⟨first,tail⟩
  · exact fun ⟨a,b⟩ => ⟨_,a,b⟩

end JsProof.Test262.IntrinsicPlans

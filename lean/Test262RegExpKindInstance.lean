import Test262RegExpKindCreation

/-! The inherited @@hasInstance operation first checks callability
of the unbound constructor and gets its prototype. isPrototypeOf
instead receives the prototype as this. They agree on these paths
because both reach the same ordinary prototype chain. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpKind
open Objects
open Values (Text)
open RegExpMatch (Resolved resolve resolved Lookup)
open PrimitiveHome (key)

inductive Query where
  | typeName (expected : Text)
  | constructorIs (x : Family)
  | instanceOf (x : Family) (expected : Bool)
  | isPrototypeOf (x : Family) (expected : Bool)
  deriving Lean.ToExpr, Repr

def ctorPath (r : Frame) (x : Family) : List Lookup :=
  [⟨r.id,key "constructor",.object x.id⟩,x.global]

def instancePath (x : Family) := [x.global,x.hook,x.prototype]
def prototypePath (x : Family) := [x.global,x.prototype,x.method]

def instanceRead (r : Frame) (x : Family) :=
  (resolve r.heap (instancePath x) && r.caps.callable hasFn) && r.caps.callable x.id

def prototypeRead (r : Frame) (x : Family) :=
  resolve r.heap (prototypePath x) && r.caps.callable isProtoFn

def query (r : Frame) : Query → Bool
  | .typeName s => decide (IntrinsicType.typeOf r.caps.callable (.object r.id) = .primitive (.text s))
  | .constructorIs x => resolve r.heap (ctorPath r x)
  | .instanceOf x b => instanceRead r x && decide (Lineage.contains r.heap r.id x.origin = some b)
  | .isPrototypeOf x b =>
    prototypeRead r x && decide (Lineage.contains r.heap r.id x.origin = some b)

inductive Observed (r : Frame) : Query → Prop where
  | typeName : IntrinsicType.typeOf r.caps.callable (.object r.id) = .primitive (.text s) →
      Observed r (.typeName s)
  | constructorIs : Resolved r.heap (ctorPath r x) → Observed r (.constructorIs x)
  | instanceOf : Resolved r.heap (instancePath x) → r.caps.callable hasFn = true →
      r.caps.callable x.id = true → Lineage.contains r.heap r.id x.origin = some b →
      (b = true ↔ Reach r.heap r.id x.origin) → Observed r (.instanceOf x b)
  | isPrototypeOf : Resolved r.heap (prototypePath x) → r.caps.callable isProtoFn = true →
      Lineage.isPrototypeOf boxing r.heap (.object x.origin) (.object r.id) =
        some (.normal b,r.heap) →
      (b = true ↔ Reach r.heap r.id x.origin) → Observed r (.isPrototypeOf x b)

theorem prototype_call {r : Frame} {x : Family}
    (hit : Lineage.contains r.heap r.id x.origin = some b) :
    Lineage.isPrototypeOf boxing r.heap (.object x.origin) (.object r.id) = some (.normal b,r.heap) := by
  change (do return (Completion.normal (← Lineage.contains r.heap r.id x.origin),r.heap)) =
    some (.normal b,r.heap)
  rw [hit]
  rfl

theorem observed (ok : query r q = true) : Observed r q := by
  cases q with
  | typeName => exact .typeName (of_decide_eq_true ok)
  | constructorIs => exact .constructorIs (resolved ok)
  | instanceOf x b =>
    obtain ⟨reads,hit⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨path,ctor⟩ := Bool.and_eq_true_iff.mp reads
    obtain ⟨look,method⟩ := Bool.and_eq_true_iff.mp path
    have chain := of_decide_eq_true hit
    exact .instanceOf (resolved look) method ctor chain (Lineage.contains_iff chain)
  | isPrototypeOf x b =>
    obtain ⟨reads,hit⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨look,method⟩ := Bool.and_eq_true_iff.mp reads
    have chain := of_decide_eq_true hit
    exact .isPrototypeOf (resolved look) method (prototype_call chain) (Lineage.contains_iff chain)

theorem agree (one : Observed r (.instanceOf x a)) (two : Observed r (.isPrototypeOf x b)) :
    a = b := by
  cases one with
  | instanceOf _ _ _ _ iffA =>
    cases two with
    | isPrototypeOf _ _ _ iffB =>
      have same := iffA.trans iffB.symm
      cases a <;> cases b
      · rfl
      · exact same.mpr rfl
      · exact (same.mp rfl).symm
      · rfl

end JsProof.Test262.RegExpKind

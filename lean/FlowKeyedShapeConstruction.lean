import FlowKeyedShapeAccess
import FlowKeyedTableBuild

/-!
A call without a new target reaches TypeError only after all argument
effects. Reflect.construct allocates its own object when validating an
ordinary target. Iterator methods are checked for identity on both the
prototype and the constructed receiver before rejection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedShapeComposition
open Values Objects Flow.Linear KeyedShape
open GeneratorMeta (V key flag num str Probe repack)
open KeyedTable (Brand Initial)
open KeyedTableComposition (expect)
open ObjectBox (World)
open KeyedGate (Trace)
variable {s : Site} {h t : World} {p : Pair} {d : Datum} {q : Probe} {a b : Claim}
  {x : Brand} {args : Initial} {expected writes : Bool} {i : ObjectId} {k : Key}
  {prog : KeyedShape.Program} {use : Helper} {strict : Bool}


open KeyedTableComposition (source source_eq constructPlan construct_eq constructed)
open KeyedProbe (discard)

variable {u z : KeyedTable.State} {a₁ a₂ : Initial}

def gate (target : Option ObjectId) (body : ObjectId → Code KeyedTable.State (Objects.Completion Unit)) :
    Code KeyedTable.State (Objects.Completion Unit) :=
  match target with
  | none => .done .typeError
  | some i => body i

theorem no_target (body : ObjectId → Code KeyedTable.State (Objects.Completion Unit)) :
    Trace (gate none body) u .typeError u := trace_iff.mpr rfl

def ordinary (x : Brand) (a : Initial) : Code KeyedTable.State Unit :=
  (source a).bind fun _ =>
  (gate none (fun _ => .blocked ("unexpected construction of " ++ x.label))).bind fun
    | .typeError => .done ()
    | _ => .blocked "calling without new should fail"

theorem ordinary_eq (x : Brand) (a : Initial) (u : KeyedTable.State) :
    store (ordinary x a) u = KeyedShape.ordinary x u a := by
  rw [ordinary,KeyedShape.ordinary]
  apply store_on (source_eq ..)
  intro _ _;rfl

theorem ordinary_complete (ok : Ordinary x u z args) : KeyedShape.ordinary x u args = some z := by
  obtain ⟨_,read,_⟩ := ok
  exact repack read rfl

theorem ordinary_iff : Trace (ordinary x args) u () z ↔ Ordinary x u z args := by
  rw [Trace,store_trace,ordinary_eq];exact ⟨ordinary_sound,ordinary_complete⟩

def direct (x : Brand) (a b : Initial) :=
  discard initial ((ordinary x a).bind fun _ => ordinary x b)

theorem direct_iff : Query.eval (direct x a₁ a₂) = some () ↔ Direct x a₁ a₂ := by
  rw [direct,KeyedProbe.done_iff]
  constructor
  · rintro ⟨t,ran⟩
    obtain ⟨u,first,second⟩ := KeyedProbe.then_iff.mp ran
    exact ⟨u,t,ordinary_iff.mp first,ordinary_iff.mp second⟩
  · rintro ⟨u,t,first,second⟩
    exact ⟨t,KeyedProbe.then_iff.mpr ⟨u,ordinary_iff.mpr first,ordinary_iff.mpr second⟩⟩

theorem direct_complete (ok : Direct x a₁ a₂) : KeyedShape.direct x a₁ a₂ = some () := by
  obtain ⟨_,_,first,second⟩ := ok
  exact repack (ordinary_complete first) (repack (ordinary_complete second) rfl)

def probe (x : Brand) : Query.Op Unit :=
  fetch (ObjectBox.read realm (KeyedTable.ctor x) (key "prototype")) fun
    | .object proto =>
      let (i,_) := realm.allocate (Boxing.blank proto)
      insist (realm.node i).isNone (.done ())
    | _ => .blocked "missing prototype"

theorem probe_eq (x : Brand) : Query.eval (probe x) = KeyedShape.probe x := by
  rw [probe,Query.lookup,KeyedShape.probe,KeyedTable.allocate]
  cases ObjectBox.read realm (KeyedTable.ctor x) (key "prototype") with
  | none => rfl
  | some v =>
    cases v with
    | object proto =>
      dsimp only [Bind.bind,Option.bind,Pure.pure]
      rw [Query.test]
      cases (realm.node (realm.allocate (Boxing.blank proto)).1).isNone <;> rfl
    | _ => rfl

theorem probe_complete (ok : Reflected x) : KeyedShape.probe x = some () := by
  obtain ⟨_,_,i,t,made,none⟩ := ok
  exact repack ((KeyedTable.allocate_iff (args := [])).mpr made) (by dsimp only;rw [none];rfl)

def positive (x : Brand) (expected : Bool) (args : Initial) : Query.Op Unit :=
  insist (decide (helper (.collection x) = expected)) <|
  (probe x).bind fun _ => discard initial (constructPlan (.direct x) args)

theorem positive_iff :
    Query.eval (positive x expected args) = some () ↔ Positive x expected args := by
  rw [positive,Query.require_iff,decide_eq_true_eq,Query.then_iff,probe_eq,KeyedProbe.discard_iff]
  constructor
  · rintro ⟨eq,made,v,t,ran⟩;exact ⟨reflected made,eq.symm,v,t,constructed.mp ran⟩
  · rintro ⟨made,eq,v,t,ran⟩;exact ⟨eq.symm,probe_complete made,v,t,constructed.mpr ran⟩

theorem positive_complete (ok : Positive x expected args) :
    KeyedShape.positive x expected args = some () := by
  obtain ⟨made,rfl,v,t,ran⟩ := ok
  exact repack (x := ()) rfl (repack (probe_complete made)
    (repack (KeyedTable.construct_iff.mpr ran) rfl))

def standard (x : Brand) (expected : Bool) (args : Initial) : Query.Op Unit :=
  insist (!x.weak) <|
  (expect realm (KeyedTable.proto x) iterator (methodValue x)).bind fun _ =>
  insist (decide (helper (.method x) = expected)) <|
  (isolate initial (constructPlan (.direct x) args)).bind fun
    | (.object i,t) =>
      (expect t.heap i iterator (methodValue x)).bind fun _ =>
      insist (!Constructors.isConstructor (capability (.method x))) (.done ())
    | _ => .blocked "invalid collection receiver"

theorem standard_eq (x : Brand) (expected : Bool) (args : Initial) :
    Query.eval (standard x expected args) = KeyedShape.standard x expected args := by
  rw [standard,Query.test,KeyedShape.standard]
  apply continue_eq;intro _
  rw [Query.bind,KeyedTableComposition.expect_eq];apply continue_eq;intro _
  rw [Query.test];apply continue_eq;intro _
  rw [Query.bind,Query.run,construct_eq];apply continue_eq;rintro ⟨v,t⟩
  cases v with
  | object =>
    dsimp only
    rw [Query.bind,KeyedTableComposition.expect_eq];apply continue_eq;intro _;rfl
  | _ => rfl

theorem standard_complete (ok : Standard x expected args) :
    KeyedShape.standard x expected args = some () := by
  obtain ⟨strong,found,helper,i,t,made,method,_⟩ := ok
  have eq := Constructors.helper_exact helper
  subst expected
  exact repack (x := ()) (by rw [strong];rfl) (repack (KeyedTable.verify_iff.mpr found)
    (repack (x := ()) rfl (repack (KeyedTable.construct_iff.mpr made)
      (repack (KeyedTable.verify_iff.mpr method) rfl))))

end JsProof.Test262.KeyedShapeComposition

import Test262JSONContainerHeap
import Test262JSONDirect
import ObjectLineage

/-! Read the original object's prototype independently of the property
named "__proto__". All field observations in this fragment are required
to resolve on an own writable, enumerable and configurable data slot. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONMember
open Objects Values
open GeneratorMeta (V Store)

inductive Claim where
  | objectPrototype
  | array (field : Key)
  | same (field : Key) (literal : JSONDirect.Literal)
  deriving Repr, Lean.ToExpr

structure Program where
  source : Text
  claims : List Claim
  deriving Repr, Lean.ToExpr

def holds (h : Store) (o : Object) : Claim → Bool
  | .objectPrototype => decide (o.prototype = some 0)
  | .array k =>
    match o.own k with
    | some (.data (.object j) true true true) =>
      (h.node j).any fun child => decide (child.prototype = some 1)
    | _ => false
  | .same k literal =>
    literal.eval.any fun d => decide (o.own k = some (.fresh (.primitive d)))

def OwnRead (h : Store) (i : ObjectId) (k : Key) (v : V) : Prop :=
  (∃ o, h.node i = some o ∧ o.own k = some (.fresh v)) ∧
    ∀ calls, Get calls h i k (.object i) 1 (.normal v,h)

theorem own_read {h : Store} {i o k v} (hit : h.node i = some o)
    (slot : o.own k = some (.fresh v)) : OwnRead h i k v :=
  ⟨⟨o,hit,slot⟩,fun _ => ⟨_,.own hit slot,.data⟩⟩

inductive Seen (h : Store) (i : ObjectId) : Claim → Prop where
  | prototype
      (call : ∀ r, Lineage.objectGet r h (.object i) = some (.normal (.object 0),h)) :
      Seen h i .objectPrototype
  | array (read : OwnRead h i k (.object j)) (target : h.node j = some o)
      (allocated : JSONHeap.ArrayBirth j o) : Seen h i (.array k)
  | same (read : OwnRead h i k (.primitive d)) (value : literal.eval = some d) :
      Seen h i (.same k literal)

theorem seen {h : Store} {i o claim} (memory : JSONHeap.Created h)
    (hit : h.node i = some o) (ok : holds h o claim = true) : Seen h i claim := by
  cases claim with
  | objectPrototype =>
    have parent : o.prototype = some 0 := of_decide_eq_true ok
    apply Seen.prototype
    intro r
    rw [Lineage.object_agrees,Lineage.reflectGet,Lineage.direct,hit]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [parent]
    rfl
  | array k =>
    rw [holds] at ok
    cases entry : o.own k with
    | none => rw [entry] at ok; cases ok
    | some d =>
      rw [entry] at ok
      cases d with
      | accessor => cases ok
      | data v w e c =>
        cases v with
        | primitive | symbol => cases ok
        | object j =>
          cases w <;> cases e <;> cases c <;> try cases ok
          dsimp only at ok
          cases child : h.node j with
          | none => rw [child] at ok; cases ok
          | some target =>
            rw [child] at ok
            exact .array (own_read hit entry) child
              ((JSONHeap.array_iff memory child).mp (of_decide_eq_true ok))
  | same k literal =>
    rw [holds] at ok
    cases expected : literal.eval with
    | none => rw [expected] at ok; cases ok
    | some d =>
      rw [expected] at ok
      exact .same (own_read hit (of_decide_eq_true ok)) expected

def check (p : Program) : Bool :=
  !p.claims.isEmpty &&
    match JSONGrammar.parseText p.source with
    | some (.normal (.object i) h) => (h.node i).any fun o => p.claims.all (holds h o)
    | _ => false

def Verified (p : Program) :=
  p.claims.isEmpty = false ∧ ∃ i h,
    JSONDirect.Called none (.scalar (.plain (.text p.source))) (.normal (.object i) h) ∧
    JSONHeap.Created h ∧ ∀ a ∈ p.claims, Seen h i a

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨someTests,ok⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨Bool.eq_false_iff.mpr (fun yes => by rw [yes] at someTests; cases someTests),?_⟩
  cases body : JSONGrammar.parseText p.source with
  | none => rw [body] at ok; cases ok
  | some out =>
    rw [body] at ok
    cases out with
    | typeError | syntaxError => cases ok
    | normal v h =>
      cases v with
      | primitive | symbol => cases ok
      | object i =>
        dsimp only at ok
        cases node : h.node i with
        | none => rw [node] at ok; cases ok
        | some o =>
          rw [node] at ok
          have parsed := JSONGrammar.parsed_text body
          obtain ⟨grammar,meaning⟩ := parsed
          have memory := JSONHeap.created meaning
          exact ⟨i,h,.scalar rfl .text (.normal grammar meaning),memory,
            fun a mem => seen memory node ((checked_all _ _).mp ok _ mem)⟩

end JsProof.Test262.JSONMember

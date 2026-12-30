import Test262SmFinallyLaws
import Test262GeneratorMetaCreate
import Test262GeneratorMetaGraph

/-!
Per-generator allocation and the two independently observed fields. A thrown value is compared at the catch site. The outer flag check is accounted for by the driver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmFinally
open Objects
open GeneratorMeta (V Store key num flag objectProto)
open GeneratorControl (Flow Trace drive)
open YieldDelegate (Request)

inductive Query where
  | next
  | leave (n : Nat)
  | raise (n : Nat)
  deriving Repr, Lean.ToExpr

def Query.request : Query → Request
  | .next => ⟨.next,.undef⟩
  | .leave n => ⟨.leave,num n⟩
  | .raise n => ⟨.raise,num n⟩

def Query.method : Query → GeneratorMeta.Method
  | .next => .next
  | .leave _ => .leave
  | .raise _ => .raise

inductive Expect where
  | result (value : Nat) (done : Bool)
  | failure (reason : Nat)
  deriving Repr, Lean.ToExpr

def data (h : Store) (i : ObjectId) (k : Key) (expected : Values.Datum) : Bool :=
  match h.node i with
  | none => false
  | some o => match o.own k with
    | some (.data (.primitive actual) true true true) => Harness.same actual expected
    | _ => false

def Seen (h : Store) (i : ObjectId) (k : Key) (v : Values.Datum) :=
  ∃ o, h.node i = some o ∧ o.own k = some (.fresh (.primitive v))

theorem data_iff {h i k v} : data h i k v = true ↔ Seen h i k v := by
  constructor
  · intro ok
    unfold data at ok
    split at ok
    · cases ok
    · rename_i o node
      split at ok
      · rename_i actual own
        cases (Harness.same_iff ..).mp ok
        exact ⟨o,node,own⟩
      · cases ok
  · rintro ⟨o,node,own⟩
    unfold data
    rw [node]
    change (match o.own k with
      | some (.data (.primitive actual) true true true) => Harness.same actual v
      | _ => false) = true
    rw [own]
    exact (Harness.same_iff v v).mpr rfl

theorem Seen.read {h i k v} (s : Seen h i k v) (call : Calls Unit) :
    Get call h i k (.object i) 1 (.normal (.primitive v),h) := by
  obtain ⟨_,node,own⟩ := s
  exact ⟨_,.own node own,.data⟩

def check (expected : Expect) (out : Answer) :=
  match expected,out.1 with
  | .result n b,.normal i =>
      data out.2.store i (key "value") (.number (.ofNat n)) &&
      data out.2.store i (key "done") (.flag b)
  | .failure n,.throwValue (.primitive actual) => Harness.same actual (.number (.ofNat n))
  | _,_ => false

def Observed (expected : Expect) (out : Answer) : Prop :=
  match expected with
  | .result n b =>
      ∃ i, out.1 = Completion.normal i ∧ Seen out.2.store i (key "value") (.number (.ofNat n)) ∧
        Seen out.2.store i (key "done") (.flag b)
  | .failure n => out.1 = Completion.throwValue (num n)

theorem check_iff {expected out} : check expected out = true ↔ Observed expected out := by
  constructor
  · intro ok
    unfold check at ok
    split at ok
    · rename_i n b i _ eq
      rw [Bool.and_eq_true] at ok
      exact ⟨_,eq,data_iff.mp ok.1,data_iff.mp ok.2⟩
    · rename_i n actual _ eq
      cases (Harness.same_iff ..).mp ok
      exact eq
    · cases ok
  · intro seen
    cases expected with
    | result n b =>
      obtain ⟨i,eq,value,done⟩ := seen
      unfold check
      rw [eq]
      change (data _ _ _ _ && data _ _ _ _) = true
      rw [data_iff.mpr value,data_iff.mpr done];rfl
    | failure n =>
      unfold check
      change out.1 = Completion.throwValue (num n) at seen
      rw [seen]
      exact (Harness.same_iff _ _).mpr rfl

structure Launch where
  f : ObjectId
  g : ObjectId
  heap : Store

def launch (h : Store) : Launch :=
  let (p,t) := h.allocate GeneratorMeta.prototypeObject
  let (f,u) := t.allocate (GeneratorMeta.generatorObject p "f" {})
  let (g,k) := u.allocate {prototype := some p}
  ⟨f,g,k⟩

theorem allocated (h : Store) :
    let s := launch h
    ∃ p body, s.heap.node s.f = some body ∧
      body.own (key "prototype") = some (.data (.object p) true false false) ∧
      s.heap.node s.g = some {prototype := some p} ∧
      s.heap.node p = some GeneratorMeta.prototypeObject ∧ s.f ≠ s.g ∧
      ∀ i o, h.node i = some o → s.heap.node i = some o := by
  let t := h.allocate GeneratorMeta.prototypeObject
  let u := t.2.allocate (GeneratorMeta.generatorObject t.1 "f" {})
  have f : u.2.node u.1 = some (GeneratorMeta.generatorObject t.1 "f" {}) := t.2.node_allocate _
  exact ⟨t.1,_,Heap.allocate_preserves f _,GeneratorMeta.generator_slot ..,u.2.node_allocate _,
    Heap.allocate_preserves (Heap.allocate_preserves (h.node_allocate _) _) _,
    Nat.ne_of_lt (Heap.node_lt f),fun _ _ old =>
      Heap.allocate_preserves (Heap.allocate_preserves (Heap.allocate_preserves old _) _) _⟩

end JsProof.Test262.SmFinally

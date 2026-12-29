import Test262JSONLockedStatus

/-! Verify the callback's two independent key tests. The certificate
requires one failed update to the target member of the returned root
and an own non-configurable data descriptor at the end. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONLocked
open Objects JSONReviver JSONInspection
open Values (Text Datum)
open GeneratorMeta (V Store)

structure Program where
  source : Text
  trigger : Text
  target : Text
  reply : JSONDirect.Literal
  claims : List Query
  deriving Repr, Lean.ToExpr

def callback (p : Program) (source : Store) (reply : Datum) : Handler History :=
  fun s i k v =>
    let step := if k = p.trigger then lock source s i p.target else some (.normal (),s)
    Reviver.thenDo step fun _ t =>
      some (.normal (if k = p.target then .primitive reply else v),t)

def world (p : Program) (reply : Datum) (input : Store) :=
  tracked input (callback p input reply)

def stayed (s : Heap History) (i : ObjectId) (k : Text) : Bool :=
  (s.node i).any fun o =>
    match o.own (.string k) with
    | some (.data _ true true false) => true
    | _ => false

theorem retained {s i k} (ok : stayed s i k = true) :
    ∃ o v, s.node i = some o ∧ o.own (.string k) = some (.data v true true false) := by
  unfold stayed at ok
  cases node : s.node i with
  | none => rw [node] at ok; cases ok
  | some o =>
    rw [node] at ok
    dsimp only [Option.any] at ok
    cases slot : o.own (.string k) with
    | none => rw [slot] at ok; cases ok
    | some d =>
      rw [slot] at ok
      cases d with
      | accessor => cases ok
      | data v w e c =>
        cases w <;> cases e <;> cases c <;> try cases ok
        exact ⟨o,v,rfl,slot⟩

def result (p : Program) (reply : Datum) (root : V) : Outcome History V → Bool
  | (.normal (.object i),s) =>
    decide (root = .object i) && decide (s.extra = [⟨i,p.target,.primitive reply⟩]) &&
      stayed s i p.target && observed s i p.claims
  | _ => false

inductive Accepted (p : Program) (reply : Datum) : V → Outcome History V → Prop where
  | declined {s : Heap History} (history : s.extra = [⟨i,p.target,.primitive reply⟩])
      (node : s.node i = some o) (slot : o.own (.string p.target) = some (.data v true true false))
      (claims : ∀ q ∈ p.claims, Answer s i q) :
      Accepted p reply (.object i) (.normal (.object i),s)

theorem accepted {p reply root out} (ok : result p reply root out = true) :
    Accepted p reply root out := by
  obtain ⟨c,h⟩ := out
  cases c with
  | typeError | throwValue => cases ok
  | normal v =>
    cases v with
    | primitive | symbol => cases ok
    | object i =>
      obtain ⟨previous,reads⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨identity,finalSlot⟩ := Bool.and_eq_true_iff.mp previous
      obtain ⟨returned,history⟩ := Bool.and_eq_true_iff.mp identity
      obtain ⟨o,v,node,slot⟩ := retained finalSlot
      cases of_decide_eq_true returned
      exact .declined (of_decide_eq_true history) node slot (observations reads)

def check (p : Program) : Bool :=
  p.reply.eval.any fun reply => rootRun p.source [] (world p reply) (result p reply)

def Verified (p : Program) :=
  ∃ reply, p.reply.eval = some reply ∧ Execution p.source [] (world p reply) (Accepted p reply)

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases reply : p.reply.eval with
  | none => rw [reply] at ok; cases ok
  | some d =>
    rw [reply] at ok
    exact ⟨d,reply,execution (fun h => free h (callback p h d)) accepted ok⟩

end JsProof.Test262.JSONLocked

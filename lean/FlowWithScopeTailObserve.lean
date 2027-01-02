import FlowWithScopeTailActions

/-!
Check the suffix through a lookup closed over the actual write log
and final key. A sequence that fails on its first comparison never
executes the second.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScopeTailComposition
open WithScopeTail
open WithScope (Stmt Atom)
open GeneratorMeta (V)
open Flow.Linear (Code effect fetch)
variable {s t : Writes} {ctx : WithScopeTail.Context} {p : WithScopeTail.Plan}
  {m n : WithScope.Machine} {order : List String} {x : String}

def compare (p : WithScopeTail.Plan) (last : V) (a b : Atom)
    (test : V → V → Bool) : Script :=
  .read fun s =>
    let get := value p.cursor.state (p.lookup s (some last))
    fetch (get a) fun x => fetch (get b) fun y =>
      Flow.Linear.insist (test x y) (.done ())

def assertions (p : WithScopeTail.Plan) (last : V) : Stmt → Script
  | .seq a b => thenDo (assertions p last a) (assertions p last b)
  | .failIf c _ => compare p last c.left c.right (fun a b => WithScope.strictEqual a b != c.equal)
  | .same a b => compare p last a b (fun a b => decide (a = b))
  | _ => .blocked "expected an observation"

def verdict (s : Writes) (ok : Bool) : Option (Unit × Writes) :=
  if ok then some ((),s) else none

theorem compared (p : WithScopeTail.Plan) (last : V) (a b : Atom)
    (test : V → V → Bool) : effect (compare p last a b test) s =
      verdict s (WithScopeTail.compare p.cursor.state (p.lookup s (some last)) a b test) := by
  rw [compare,effect,WithScopeTail.compare]
  dsimp only
  cases value p.cursor.state (p.lookup s (some last)) a with
  | none => rfl
  | some x =>
    cases value p.cursor.state (p.lookup s (some last)) b with
    | none => rfl
    | some y =>
      change effect (Flow.Linear.insist (test x y) (.done ())) s = verdict s (test x y)
      cases test x y <;> rfl

theorem assertions_eq (p : WithScopeTail.Plan) (last : V) (b : Stmt) :
    effect (assertions p last b) s =
      verdict s (observe p.cursor.state (p.lookup s (some last)) b) := by
  induction b with
  | seq a b left right =>
    rw [assertions,thenDo,Flow.Linear.sequence,left,observe]
    cases observe p.cursor.state (p.lookup s (some last)) a with
    | false => rfl
    | true => exact right
  | failIf | same => exact compared _ _ _ _ _
  | _ => rfl

def Observed (p : WithScopeTail.Plan) (s : Writes) (last : V) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (assertions p last p.cursor.post) s)
    (Flow.VM.start (.done ()) s)

theorem observed_iff {last : V} : Observed p s last ↔ p.verdict s (some last) = true := by
  rw [Observed,Flow.Linear.trace_iff,assertions_eq]
  change verdict s (p.verdict s (some last)) = some ((),s) ↔ _
  cases p.verdict s (some last) <;> constructor <;> intro h <;> cases h <;> rfl

def Every (p : WithScopeTail.Plan) : Prop :=
  (∃ order, Schedule p.keys order) ∧
  ∀ order, Schedule p.keys order →
    Once order ∧ (∀ x, x ∈ order ↔ x ∈ p.cursor.pending ∧ x ≠ p.deleted) ∧
    ∃ s, Recorded p.ctx order s ∧ ∀ last, Observed p s last

theorem every_iff : Every p ↔ p.Success := by
  constructor
  · rintro ⟨someOrder,all⟩
    refine ⟨someOrder,fun order ok => ?_⟩
    obtain ⟨unique,exactKeys,writes,ran,checks⟩ := all order ok
    exact ⟨unique,exactKeys,writes,recorded_iff.mp ran,fun v => observed_iff.mp (checks v)⟩
  · rintro ⟨someOrder,all⟩
    refine ⟨someOrder,fun order ok => ?_⟩
    obtain ⟨unique,exactKeys,writes,ran,checks⟩ := all order ok
    exact ⟨unique,exactKeys,writes,recorded_iff.mpr ran,fun v => observed_iff.mpr (checks v)⟩

end JsProof.Test262.WithScopeTailComposition

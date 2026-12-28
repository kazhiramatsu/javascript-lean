import Test262ComputedPowerRead

/-!
The names are universally quantified and the independently parsed actual and expected Number literals remain fixed. Every successful assertion has normal completion and leaves the external store unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedPower
open Values (Number Datum Text)
open Objects (Key Object Descriptor Found Heap Outcome)
open Classes.DecimalKeys (Fixed splitBind)

inductive Completes (p : Program) (ops : Policy) : Store → List Assertion → Store → Prop
  | done : Completes p ops h [] h
  | step {a : Assertion} :
    perform (calls p.layout) h (receiver a.isStatic)
      (p.expression.reference ops a.explicit) a.operation =
        some (.normal (number a.expected),next) →
    Completes p ops next tail final → Completes p ops h (a::tail) final

theorem all_observed {p : Program} (valid : p.layout.Valid)
    {xs : List Assertion} (ok : xs.all (verify p.layout) = true) (ops : Policy) :
    let h := initialized p.layout (p.expression.key ops)
    Completes p ops h xs h := by
  induction xs with
  | nil => exact .done
  | cons a rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    apply Completes.step _ (ih ok.2)
    rw [reference_key]
    exact observed valid ok.1 _

/-- Both the source-level result calculation and the ordinary object
execution must agree on every fixed expected Number. -/
def Effects (p : Program) : Prop :=
  (∀ a ∈ p.statements, p.layout.result a = some a.expected) ∧
  ∀ ops : Policy, let h := initialized p.layout (p.expression.key ops)
                 Completes p ops h p.statements h

private theorem checked_all {l : Layout} {xs : List Assertion} :
    xs.all (verify l) = true ↔ ∀ a ∈ xs, l.result a = some a.expected := by
  induction xs with
  | nil => exact ⟨fun _ _ m => (nomatch m),fun _ => rfl⟩
  | cons a rest ih =>
    rw [List.all_cons,Bool.and_eq_true]
    constructor
    · rintro ⟨head,tail⟩ x m
      cases m with
      | head => exact of_decide_eq_true head
      | tail _ inside => exact ih.mp tail x inside
    · intro h
      exact ⟨decide_eq_true (h a (.head _)),ih.mpr (fun x m => h x (.tail _ m))⟩

theorem check_iff {ts p} (parsed : parse ts = some p) : check p = true ↔ Effects p := by
  obtain ⟨_,_,_,valid,_⟩ := decoded parsed
  exact ⟨fun ok => ⟨checked_all.mp ok,all_observed valid ok⟩,fun ok => checked_all.mpr ok.1⟩

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Effects p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff parsed).mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff parsed).mpr ok⟩

theorem Pass.execution {caller src} (ok : Pass caller src) :
    ∃ ts p t, LexedWith lex caller src ts ∧
      Read.declaration ts = some (p.expression,p.layout,t) ∧
      Read.Complete p.expression p.layout.staticMember.isSome t p.statements ∧
      p.statements ≠ [] ∧ Effects p := by
  obtain ⟨ts,p,tokens,parsed,exec⟩ := ok
  obtain ⟨rest,decl,reads,_,nonempty⟩ := decoded parsed
  exact ⟨ts,p,rest,tokens,decl,reads,nonempty,exec⟩

end JsProof.Test262.ComputedPower

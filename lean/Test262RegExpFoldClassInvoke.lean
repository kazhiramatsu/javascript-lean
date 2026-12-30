import Test262RegExpFoldClassReader

/-! Every direct invocation allocates a fresh literal and checks the
actual array or null from intrinsic exec. The specialized character
test is valid for every matcher cursor drawn from the subject. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpFoldClass
open Objects
open Values (Text)
open RegExpSimple (Edition Atom)
open RegExpUnicodeRows (Query Checked)
open TypedArrayBrands (Tokens Reader)
open RegExpCursor (create)
open RegExpSimple (code alphabet Spec)
open RegExpUnicodeExec (initial)
open RegExpUnicodeRows (step)

def execute (e : Edition) (a : Spec) (g : Group) :=
  let (c,h) := create ⟨code e a g.query.subject,g.pattern.flags⟩ initial
  step c h g.query

def Satisfies (e : Edition) (a : Spec) (g : Group) : Prop :=
  let subject := g.query.subject
  let rx := code e a subject
  let (c,h) := create ⟨rx,g.pattern.flags⟩ initial
  initial.node c.id = none ∧ h.node c.id = some StringFlags.literal ∧ c.code = rx ∧
    (∀ (x : RegExpCore.Cursor) (k : RegExpCore.Continue),
      (∀ u ∈ x.rest, u ∈ alphabet subject) →
      RegExpCore.compile false rx.pattern x k =
        RegExpCore.character (a.accepts e) x k) ∧
    ∃ t, Checked c h g.query t

theorem satisfies (ok : (execute e a g).isSome = true) : Satisfies e a g := by
  obtain ⟨fresh,node,codeEq⟩ := RegExpCursor.allocated
    ⟨code e a g.query.subject,g.pattern.flags⟩ initial
  cases hit : execute e a g with
  | none => rw [hit] at ok; cases ok
  | some t => exact ⟨fresh,node,codeEq,RegExpSimple.specialized e a g.query.subject,
      t,RegExpUnicodeRows.checked hit⟩

end JsProof.Test262.RegExpFoldClass

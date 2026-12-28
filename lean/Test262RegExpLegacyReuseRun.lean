import Test262RegExpReuseFrame
import Test262RegExpLegacyPattern
import ObjectGlobalBinding

/-! Lexical declaration, then any nonempty sequence of tests through
the same binding in a fresh Script realm. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLegacyReuse
open Objects
open StringScripts (World)
open Values (Text)
open RegExpReuseFrame (Preserves trans preserved)
open PrimitiveHome (key)
open RegExpContext (Literal initial invoke Invoked invoked)

structure Row where
  input : Text
  truth : Bool
  deriving Lean.ToExpr

structure Program where
  name : String
  writable : Bool
  literal : Literal
  rows : List Row
  deriving Lean.ToExpr

def env : TopLevel.Env := ⟨(initial.node RegExpIterator.globalId).getD {},[]⟩

def kind (w : Bool) : TopLevel.Kind := if w then .mutable else .constant

def Bound (name : String) (w : Bool) (i : ObjectId) :=
  ∀ strict, ∃ a b, env.declare (.script strict) (key name) (kind w) = some a ∧
    a.read (.script strict) (key name) = none ∧
    a.initialize (key name) (.object i) = some b ∧
    b.read (.script strict) (key name) = some (.object i) ∧
    b.target = env.target

theorem bound (name : String) (w : Bool) (i : ObjectId) : Bound name w i := by
  intro strict
  cases w <;> exact ⟨_,_,rfl,TopLevel.read_head _ _ _ _,TopLevel.initialize_head _ _ _ _,
    TopLevel.read_head _ _ _ _,rfl⟩

def run (p : Literal) (i : ObjectId) : World → List Row → Option World
  | h,[] => some h
  | h,r::rs => do
    let (.normal a,t) ← invoke p.rule i .test (.text r.input) h | none
    if a.isSome = r.truth then run p i t rs else none

inductive Ran (p : Literal) (i : ObjectId) : World → List Row → World → Prop where
  | done : Ran p i h [] h
  | next : h.node i = some StringFlags.literal →
      Invoked p.rule i .test (.text r.input) h (.normal a,t) →
      a.isSome = r.truth → (r.truth = false → t = h) → Preserves h t →
      Ran p i t rs u → Ran p i h (r::rs) u

theorem ran {p : Literal} {h : World} (stateless : p.rule.header.stateful = false)
    (live : h.node i = some StringFlags.literal) (ok : run p i h rows = some u) :
    Ran p i h rows u ∧ Preserves h u := by
  induction rows generalizing h with
  | nil => cases ok;exact ⟨.done,fun _ _ old => old⟩
  | cons r rs ih =>
    obtain ⟨⟨result,t⟩,sent,rest⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | typeError | throwValue => cases rest
    | normal a =>
      dsimp only at rest
      split at rest
      next truth =>
        have first := invoked sent
        obtain ⟨keep,miss⟩ := preserved stateless live first
        obtain ⟨steps,tail⟩ := ih (keep _ _ live) rest
        refine ⟨.next live first truth ?_ keep steps,trans keep tail⟩
        intro no
        rw [no] at truth
        cases a with
        | none => exact miss rfl
        | some => cases truth
      next => cases rest

def start (p : Program) := StringFlags.create ⟨initial,{}⟩ p.literal.flags
def check (p : Program) :=
  let (i,t) := start p
  !p.literal.rule.header.stateful && (run p.literal i t.heap p.rows).isSome

def Verified (p : Program) :=
  let (i,t) := start p
  initial.node i = none ∧ StringFlags.original t.scope i = some p.literal.flags ∧
  Bound p.name p.writable i ∧ ∃ u,
    Ran p.literal i t.heap p.rows u ∧ Preserves t.heap u ∧ u.node i = some StringFlags.literal

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨inactive,found⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨fresh,live,code,_⟩ := StringFlags.fresh ⟨initial,{}⟩ p.literal.flags
  change (run p.literal (start p).1 (start p).2.heap p.rows).isSome = true at found
  cases hit : run p.literal (start p).1 (start p).2.heap p.rows with
  | none => rw [hit] at found;cases found
  | some t =>
    obtain ⟨proved,keep⟩ := ran (Bool.not_eq_true' _ |>.mp inactive) live hit
    exact ⟨fresh,code,bound _ _ _,t,proved,keep,keep _ _ live⟩

end JsProof.Test262.RegExpLegacyReuse

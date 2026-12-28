import Test262LiteralSpaceCoverage
import Test262RegExpModifierRun
import Test262BlockAbruptSequence

/-!
ES2025 §§12.9.5, 13.2.7.3 and 22.2. A literal in the expression-statement position is evaluated through RegExpCreate. Its result is present and replaces any directive's value. Source rendering plays no role.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralSpace
open Values (Text)
open Objects.RegExpSpaceTable (canonical listed)
open Objects.Assign (bind_some_iff)

open RegExpModifier (Source createRx Entered entered initial)
open RegExpContext (Literal)
open Objects (ObjectId)
open StringFlags (Realm)

def simple (c : Nat) :=
  decide (48 ≤ c ∧ c ≤ 57 ∨ 65 ≤ c ∧ c ≤ 90 ∨ c = 95 ∨ 97 ≤ c ∧ c ≤ 122)

structure Program where
  literal : Objects.RegExpFault.Input
  deriving Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let x ← RegExpModifier.spelling ts.literal
  if x.pattern.all simple then some ⟨x⟩ else none

theorem parse_iff {ts p} : parse ts = some p ↔
    RegExpModifier.spelling ts.literal = some p.literal ∧ p.literal.pattern.all simple = true := by
  constructor
  · intro ok
    obtain ⟨x,h,r⟩ := bind_some_iff.mp ok
    split at r
    next valid => cases r; exact ⟨h,valid⟩
    next => cases r
  · rintro ⟨h,v⟩
    refine bind_some_iff.mpr ⟨_,h,?_⟩
    rw [ite_eq_left v]

def make (p : Program) (r : Realm) := createRx r ⟨p.literal,false⟩

abbrev Action := TryFlow.Action Realm Objects.Value

def expression (p : Program) : Action := fun r => do
  let (_,i,t) ← make p r
  pure (.normal (some (.object i)),t)

def directive (strict : Bool) : Action :=
  if strict then TryFlow.value (GeneratorMeta.str "use strict") else TryFlow.empty

def body (strict : Bool) (p : Program) := BlockAbrupt.follow (directive strict) (expression p)

structure Returns (r : Realm) (p : Program) (i : ObjectId) (t : Realm) : Prop where
  object : ∃ q, make p r = some (q,i,t) ∧ Entered r ⟨p.literal,false⟩ q i t
  evaluation : ∀ strict, body strict p r = some (.normal (some (.object i)),t)

theorem created {r p q i t} (ok : make p r = some (q,i,t)) : Returns r p i t := by
  have expr : expression p r = some (.normal (some (.object i)),t) := by
    rw [expression,ok]
    rfl
  refine ⟨⟨q,ok,entered ok⟩,?_⟩
  intro strict
  cases strict
  · exact BlockAbrupt.present_wins (a := directive false) (s := r) (prior := none) rfl expr
  · exact BlockAbrupt.present_wins (a := directive true) (s := r)
      (prior := some (GeneratorMeta.str "use strict")) rfl expr

theorem Returns.retained {r p i t} (ok : Returns r p i t) :
    r.heap.node i = none ∧ t.heap.node i = some StringFlags.literal ∧
    StringFlags.original t.scope i = some p.literal.code ∧
    ∀ k o, r.heap.node k = some o → t.heap.node k = some o := by
  obtain ⟨q,_,e⟩ := ok.object
  obtain ⟨_,_,_,_,_,decoded,_⟩ := e.initialized
  exact ⟨e.fresh,e.receiver,e.flags.trans (congrArg some decoded.flags),e.frame⟩

def check (p : Program) := (make p initial).isSome
def Effects (p : Program) := ∃ i t, Returns initial p i t

theorem check_iff (p) : check p = true ↔ Effects p := by
  constructor
  · intro ok
    cases h : make p initial with
    | none => rw [check,h] at ok; cases ok
    | some witness =>
      obtain ⟨q,i,t⟩ := witness
      exact ⟨i,t,created h⟩
  · rintro ⟨_,_,⟨⟨_,hit,_⟩,_⟩⟩
    rw [check,hit]; rfl

end JsProof.Test262.LiteralSpace

import Test262DateAppearanceTag

/-!
All rows share one realm. Each constructor extends the heap, so every
previous allocation survives later calls. Numeric field construction
uses the UTC host convention of the Date calendar model.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateAppearance
open Objects Objects.Dates Values
open GeneratorMeta (V key str)
open IntrinsicOwn (Reads)

inductive Probe where
  | kind (expected : Text)
  | defined
  | protoKind (expected : Text)
  | parent (expected : Bool)
  | identical
  | tag (borrowed : Bool) (expected : Text)
  deriving Repr, Lean.ToExpr

structure Row where
  input : Dates.Input
  probe : Probe
  deriving Repr, Lean.ToExpr

structure Program where
  swapped : Bool
  rows : List Row
  deriving Repr, Lean.ToExpr

def Probe.check (swapped : Bool) : Probe → Bool
  | .kind s | .protoKind s => decide (str "object" = .primitive (.text s))
  | .defined | .identical => true
  | .parent b => b
  | .tag borrowed s => decide (borrowed = swapped) &&
      decide (str "[object Date]" = .primitive (.text s))

variable {S : Type} {w t u : World S} {swapped : Bool} {i : ObjectId}

def Observed (w : World S) (i : ObjectId) : Probe → Prop
  | .kind s => IntrinsicType.typeOf callable (.object i) = .primitive (.text s)
  | .defined => Objects.Value.object i ≠ .undef
  | .protoKind s => IntrinsicType.typeOf callable (.object 1) = .primitive (.text s)
  | .parent b => Lineage.isPrototypeOf (boxes S) w.heap (.object 1) (.object i) = some (.normal b,w.heap)
  | .identical => ∃ c, Reads w.heap 0 (key "prototype") (.object 1) ∧
      (∀ call, Get call w.heap i (key "constructor") (.object i) 2 (.normal (.object c),w.heap)) ∧
      Reads w.heap c (key "prototype") (.object 1)
  | .tag borrowed s =>
      (if borrowed then ∀ c, Get c w.heap i (key "toString") (.object i) 2 (.normal (.object 8),w.heap)
      else ∀ c, Get c w.heap 8 (key "call") (.object 8) 2 (.normal (.object 4),w.heap)) ∧
      Tagging.Describes (tagging w) w.heap (.object i) (.normal (.primitive (.text s)),w.heap)

theorem observed {p} (available : Visible swapped w i) (ok : Probe.check swapped p = true) :
    Observed w i p := by
  cases p with
  | kind s => exact available.kind.trans (of_decide_eq_true ok)
  | defined => exact available.defined
  | protoKind s => exact available.parentKind.trans (of_decide_eq_true ok)
  | parent b =>
    change b = true at ok
    cases ok
    exact available.isPrototypeOf
  | identical => exact ⟨0,available.proto,available.ctor,available.proto⟩
  | tag use s =>
    obtain ⟨same,expect⟩ := Bool.and_eq_true_iff.mp ok
    have eq := of_decide_eq_true expect
    rw [Observed,← eq]
    cases use with
    | false => exact ⟨available.call,available.tag⟩
    | true => exact ⟨available.borrowed (of_decide_eq_true same).symm,available.tag⟩

def validRow (swapped : Bool) (r : Row) :=
  r.input.eval.isSome && r.probe.check swapped

def check (p : Program) := decide (p.rows.isEmpty = false) && p.rows.all (validRow p.swapped)

inductive Rows (swapped : Bool) : World S → List Row → World S → Prop where
  | nil {w : World S} : Rows swapped w [] w
  | next {r : Row} {w t u : World S} {i : ObjectId} :
      Construct r.input e → DateRealm.Created realm w e i t →
      Visible swapped t i → Observed t i r.probe →
      Rows swapped t rs u → Rows swapped w (r::rs) u

theorem Rows.keeps {rows} (done : Rows swapped w rows u) : w.extendsHeap u := by
  induction done with
  | nil => exact World.refl _
  | next _ made _ _ _ ih => exact World.append made.extendsOld ih

theorem ran {rows} (pre : Ready swapped w) (ok : List.all rows (validRow swapped) = true) :
    ∃ u, Rows swapped w rows u := by
  induction rows generalizing w with
  | nil => exact ⟨w,.nil⟩
  | cons r rs ih =>
    rw [List.all_cons] at ok
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨known,test⟩ := Bool.and_eq_true_iff.mp one
    cases got : r.input.eval with
    | none => rw [got] at known; cases known
    | some e =>
      obtain ⟨formed,valid⟩ := construct got
      obtain ⟨i,t,made,post,plain⟩ := pre.allocate valid
      obtain ⟨u,tail⟩ := ih post rest
      have seen := visible post made.holds plain
      exact ⟨u,.next formed made seen (observed seen test) tail⟩

def Verified (p : Program) : Prop :=
  p.rows.isEmpty = false ∧
  ∀ (S : Type) (s : S), (p.swapped = true → Replaced s) ∧
    ∃ u, Rows p.swapped (initial p.swapped s) p.rows u

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨used,tests⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨of_decide_eq_true used,fun _ s => ⟨fun _ => replaced _,ran (ready _ s) tests⟩⟩

end JsProof.Test262.DateAppearance

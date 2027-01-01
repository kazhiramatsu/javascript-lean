import FlowTemporalWrapInvoke
import FlowTemporalTraverseArray

/-!
Calculate each fresh lexical environment and its initialized
largestUnit binding from the observed label. Lifting this action
to the generic dense traversal fixes the otherwise hidden slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrapComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalWrap (Block Assertion)
variable {xs ys : List Assertion} {q : Block} {qs rs : List Block}

open TemporalWrap (unitKey cell units)
open TemporalDistanceComposition (bindings bindings_iff)
open TemporalDay (Extension)
variable {st : Store}

def turn (strict : Bool) (r : Host) (c : Context) (e : Env)
    (st : Store) (xs : List Assertion) : TemporalTraversal.Step Text S := fun label w a => do
  let g ← bindings strict .constant e [unitKey]
  let f ← g.initialize unitKey (cell label)
  invokeAll strict r c f st label xs w a

theorem turn_exact (strict : Bool) (live : TemporalDistance.Live r c.p w)
    (ready : TemporalMove.State r.prior c st e w a) (fresh : TemporalDay.found e unitKey = none)
    (uses : ∀ x ∈ xs, x.unit.isNone = true)
    (ok : ∀ label ∈ units, TemporalWrap.tests c st xs label) :
    TemporalTraversal.Models (iteration strict r c e xs) (turn strict r c e st xs) units w a := by
  intro label mem t b ex
  have vacant : TemporalDay.vacant e [unitKey] := by
    intro k hk
    cases hk with
    | head => exact fresh
    | tail _ h => cases h
  obtain ⟨g,decl,wait,kept,_⟩ := TemporalDay.declare (.script strict) (by decide) vacant
  obtain ⟨f,init,_⟩ := wait.start (.script strict) (cell label)
  have next : TemporalMove.State r.prior c st f t b :=
    (ready.extend ex).locals rfl (fun h => init.keeps (kept _ _ h))
  obtain ⟨hit,noWrite⟩ := init.now.read (.script strict)
  have reads : TemporalWrap.Reads strict f xs label := by
    intro x hx
    have flag := uses x hx
    unfold Assertion.text Assertion.call
    cases eq : x.unit with
    | none => exact ⟨hit,rfl⟩
    | some _ => rw [eq] at flag; contradiction
  obtain ⟨u,l,result,ran,post⟩ := invoke_exact strict (loop:=true) (live.keep ex.kept) next
    (fun _ => reads) (ok label mem)
  have enter := TemporalMoveComposition.constants_iff.mpr decl
  exact ⟨u,l,Assign.bind_some_iff.mpr ⟨g,bindings_iff.mp enter,
    Assign.bind_some_iff.mpr ⟨f,init.init,result⟩⟩,
    choose_iff.mpr ⟨g,before_iff.mpr ⟨enter,choose_iff.mpr ⟨f,before_iff.mpr
      ⟨⟨initialize_iff.mpr init,noWrite⟩,ran⟩⟩⟩⟩,post⟩

def visit (strict : Bool) (r : Host) (c : Context) (e : Env) (st : Store)
    (xs : List Assertion) (w : World S) (a : Calendars) :=
  TemporalTraversal.iterate r cell (turn strict r c e st xs) units w a

theorem visit_exact (strict : Bool) (host : TemporalMatrix.Ready r c.p w)
    (ready : TemporalMove.State r.prior c st e w a) (fresh : TemporalDay.found e unitKey = none)
    (uses : ∀ x ∈ xs, x.unit.isNone = true)
    (ok : ∀ label ∈ units, TemporalWrap.tests c st xs label) :
    ∃ t b, visit strict r c e st xs w a = some (t,b) ∧
      Pass (repeated strict r c e xs) w a t b ∧ Extension w a t b :=
  TemporalTraversal.iterate_exact (cell:=cell)
    (turn_exact strict host.live ready fresh uses ok) host.methods (by decide)

end JsProof.Test262.TemporalWrapComposition

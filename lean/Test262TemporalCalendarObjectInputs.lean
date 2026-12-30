import Test262TemporalCalendarChange

/-!
Allocate the date-bearing inputs once. The source builds the forEach
array from five distinct const bindings and reads each once.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarObject
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready)
open TemporalTypes (TypeErrorInfo)
open TemporalPartial (Home)
open Objects.Temporal.CalendarChange (Decision Resolve receives carries convert)
open TemporalRelations (Definition Source)
variable {S : Type} {base w t u v : World S} {r : Realm} {f g : Family} {e : TypeErrorInfo}
  {i j a : ObjectId} {strict : Bool}
open TemporalPartialAccess (EligibleList Eligible Outside Configured Dense values)
open TemporalCalendarChange (Live Copy Resolved)
open TemporalPartial (Constructed)
open TemporalDay (bound Initialized Pending)
open TopLevel (Env)
variable {ids : List ObjectId} {k n : Nat}

/-- Each not-yet-visited entry is distinct, initially property-free, and
    supplies a calendar slot. This excludes PlainTime even though it is
    one of the values rejected by IsPartialTemporalObject. -/
def Inputs (r : Realm) (base w : World S) (ids : List ObjectId) :=
  EligibleList r base w ids ∧ ∀ j ∈ ids, TemporalSlot.lookup w j = some ISO.isoId

theorem preserve (known : Eligible r w i) (same : Outside w j t) :
    TemporalSlot.lookup t i = TemporalSlot.lookup w i := by
  obtain ⟨_,_,_,_,_,_,node⟩ := known
  rw [TemporalSlot.lookup,TemporalSlot.lookup,same.slots _ _ node]

theorem Inputs.more (h : Inputs r base w ids) (ext : w.extendsHeap t) : Inputs r base t ids := by
  refine ⟨h.1.more ext,?_⟩
  intro i mem
  exact (preserve (h.1.2 _ mem).2 (Outside.extend ext i)).trans (h.2 i mem)

theorem Inputs.tail (h : Inputs r base w (i::ids)) (frame : Outside w i t) :
    Inputs r base t ids := by
  refine ⟨h.1.tail frame,?_⟩
  intro j mem
  exact (preserve (h.1.2 _ (.tail _ mem)).2 frame).trans (h.2 j (.tail _ mem))

theorem Inputs.cons {src : Source} (tail : Inputs r u t ids) (ext : w.extendsHeap u)
    (more : u.extendsHeap t) (made : Constructed strict r w g src i u)
    (has : carries g = true) : Inputs r w t (i::ids) := by
  obtain ⟨_,_,_,_,_,_,alloc⟩ := made.reads
  have known : Eligible r u i := ⟨g,made.permitted,made.ready⟩
  refine ⟨tail.1.cons ext more alloc.2.2.1 known,?_⟩
  intro j mem
  rcases List.mem_cons.mp mem with rfl|inTail
  · rw [preserve known (Outside.extend more j)]
    obtain ⟨x,slot,rfl,_⟩ := made.ready
    rw [TemporalSlot.lookup,slot]
    show TemporalSlot.calendar x = _
    cases x <;> first | rfl | cases has
  · exact tail.2 j inTail

structure Entry where
  family : Family
  decl : Definition
  deriving Lean.ToExpr

def Entry.test (d : Entry) := carries d.family && TemporalPartial.usable d.family d.decl.init

def keys (ds : List Entry) := ds.map (fun d => key d.decl.name)

inductive Create (strict : Bool) (r : Realm) :
    Env → World S → List Entry → List ObjectId → Env → World S → Prop
  | nil {a : Env} {w : World S} : Create strict r a w [] [] a w
  | more {a b c : Env} {w u t : World S} {d : Entry} {ds : List Entry}
      {i : ObjectId} {ids : List ObjectId} :
      Constructed strict r w d.family d.decl.init i u →
      Initialized (.script strict) a (key d.decl.name) (.object i) b →
      Create strict r b u ds ids c t →
      c.read (.script strict) (key d.decl.name) = some (.object i) →
      Create strict r a w (d::ds) (i::ids) c t

end JsProof.Test262.TemporalCalendarObject

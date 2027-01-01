import FlowTemporalBoundaryFactory

/-!
The constituent initializers run in source order. Their array is
allocated after the last one. The retained slot facts and input names
for the published array follow from the element traces.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundaryComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At)
open TemporalDay (Extension)
open Civil.Shift (Amount)
open TemporalBoundary (Host Entry Source Start variables cursor)
open TopLevel (Env)
open TemporalDense
variable {S α : Type} {w t u m : World S} {a b l : Calendars}
  {i j h id : ObjectId} {k : Nat} {v z out : DateValue} {d : Amount} {src : Source}
  {r : Host} {strict sub back : Bool} {p : Params} {pr : TemporalBoundary.Program}
  {e f g : Env} {ds : List (Entry Amount)} {xs : List (Entry Start)}

open TemporalBoundary (Factory Slot Declarations Held Stable Made Literal)
variable {ls rs : List (Entry α)} {raw : List (String × α)}
  {make : Maker α S} {old : Factory α S} {slot : Slot α S}

def declarations (make : Maker α S) (ls : List (Entry α)) : Plan S :=
  series (fun x => make x.raw.2 x.id) ls

theorem declarations_append :
    Pass (declarations make (ls ++ rs)) w a t b ↔
      ∃ u l, Pass (declarations make ls) w a u l ∧ Pass (declarations make rs) u l t b :=
  series_append

theorem declarations_iff (ok : Creates make old) :
    Pass (declarations make ls) w a t b ↔ Declarations old w a ls t b := by
  induction ls generalizing w a with
  | nil =>
    rw [declarations,series,skip_iff]
    constructor
    · rintro ⟨rfl,rfl⟩; exact .done
    · intro h; cases h; exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨⟨name,val⟩,i⟩ := x
    rw [declarations,series,seq_iff]
    constructor
    · rintro ⟨m,l,one,more⟩; exact .more ((ok _ _ _ _ _ _).mp one) (ih.mp more)
    · intro h
      cases h with
      | more one rest => exact ⟨_,_,(ok _ _ _ _ _ _).mpr one,ih.mpr rest⟩

def build (make : Maker α S) (slot : Slot α S) (raw : List (String × α))
    (ls : List (Entry α)) : Plan S :=
  capture fun w a =>
    before (fun _ _ => ls.map Entry.raw = raw) <|
      after (declarations make ls) fun t b =>
        (∀ x ∈ ls, slot x.raw.2 t b x.id) ∧ Extension w a t b

theorem build_iff (ok : Creates make old) :
    Pass (build make slot raw ls) w a t b ↔ Made old slot w a raw ls t b := by
  rw [build,capture_iff,before_iff,after_iff,declarations_iff ok]
  exact ⟨fun ⟨names,steps,slots,ex⟩ => ⟨steps,names,slots,ex⟩,
    fun h => ⟨h.inputs,h.trace,h.stored,h.kept⟩⟩

def literal (r : Host) (make : Maker α S) (slot : Slot α S) (raw : List (String × α))
    (ls : List (Entry α)) (i : ObjectId) : Plan S :=
  seq (build make slot raw ls) (array r (ls.map Entry.cell) i)

theorem literal_iff (ok : Creates make old) (stable : Stable slot) :
    Pass (literal r make slot raw ls i) w a t b ↔ Literal r old slot w a raw ls i t b := by
  rw [literal,seq_iff]
  constructor
  · rintro ⟨m,l,first,second⟩
    obtain ⟨arr,rfl⟩ := array_iff.mp second
    have made := (build_iff ok).mp first
    have ex := TemporalDay.same arr.2.2 b
    exact ⟨⟨m,made,arr⟩,made.inputs,arr.2.1,made.stored.keep stable ex,made.kept.trans ex⟩
  · intro h
    obtain ⟨m,made,arr⟩ := h.trace
    exact ⟨m,_,(build_iff ok).mpr made,array_iff.mpr ⟨arr,rfl⟩⟩

end JsProof.Test262.TemporalBoundaryComposition

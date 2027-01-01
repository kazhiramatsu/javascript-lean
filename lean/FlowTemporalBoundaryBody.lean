import FlowTemporalBoundaryTurns

/-!
A pair of dates includes two reads before the cycle and two reads after
it. A later iteration cannot reuse the initial lexical environment or
its heap instead of the outputs of that cycle.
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

open TemporalBoundary (BoundPair BoundRow)
variable {span : Entry Amount} {start : Entry Start}

def readPair (strict : Bool) (e : Env) (id i : ObjectId) (rest : Plan S) : Plan S :=
  see strict e (key "duration") (.object id) <|
    see strict e (key "start") (.object i) rest

theorem readPair_iff {rest : Plan S} :
    Pass (readPair strict e id i rest) w a t b ↔
      TemporalBoundary.Holds strict e (key "duration") id ∧
      TemporalBoundary.Holds strict e (key "start") i ∧ Pass rest w a t b := by
  rw [readPair,see_iff,see_iff]
  exact Iff.rfl

def dates (strict : Bool) (r : Host) (pr : TemporalBoundary.Program)
    (span : Entry Amount) : Body Start S :=
  fun x e g =>
    readPair strict e span.id x.id <|
      match createDate pr.params.system pr.params.kind x.raw.2.fields with
      | none => abort
      | some v => seq (cycle strict r pr.params pr.sub x.id v span.id span.raw.2 e g)
          (readPair strict g span.id x.id skip)

theorem dates_iff : Implements (S:=S) (dates strict r pr span) (BoundPair strict r pr span) := by
  intro x e w a g u b
  rw [dates,readPair_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  cases hit : createDate pr.params.system pr.params.kind x.raw.2.fields with
  | none =>
    rw [abort_iff]
    constructor
    · exact False.elim
    · rintro ⟨⟨z,eq,_⟩,_⟩; rw [hit] at eq; cases eq
  | some v =>
    rw [seq_iff]
    constructor
    · rintro ⟨m,l,ran,last⟩
      obtain ⟨one,two,finish⟩ := readPair_iff.mp last
      obtain ⟨rfl,rfl⟩ := skip_iff.mp finish
      exact ⟨⟨v,hit,cycle_iff.mp ran⟩,one,two⟩
    · rintro ⟨⟨z,eq,ran⟩,one,two⟩
      rw [hit] at eq
      cases eq
      exact ⟨_,_,cycle_iff.mpr ran,readPair_iff.mpr ⟨one,two,skip_iff.mpr ⟨rfl,rfl⟩⟩⟩

def amounts (strict : Bool) (r : Host) (pr : TemporalBoundary.Program)
    (j : ObjectId) (xs : List (Entry Start)) : Body Amount S :=
  fun span => loop strict r j (key "start") (dates strict r pr span) xs

theorem amounts_iff :
    Implements (S:=S) (amounts strict r pr j xs) (BoundRow strict r pr j xs) :=
  fun _ _ _ _ _ _ _ => loop_iff dates_iff

def nested (strict : Bool) (r : Host) (pr : TemporalBoundary.Program) (i j : ObjectId)
    (ds : List (Entry Amount)) (xs : List (Entry Start)) (e g : Env) : Plan S :=
  loop strict r i (key "duration") (amounts strict r pr j xs) ds e g

theorem nested_iff : Pass (nested strict r pr i j ds xs e g) w a t b ↔
    TemporalBoundary.ForOf strict r i (key "duration") (BoundRow strict r pr j xs) ds e w a g t b :=
  loop_iff amounts_iff

end JsProof.Test262.TemporalBoundaryComposition

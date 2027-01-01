import FlowTemporalMatrixRest

/-!
Nested literals evaluate every row in order and allocate their outer
array last. A shorter or longer sequence of witnesses is rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrixComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host)
open TemporalMatrix (Entry Case Row Slot Message)
open TopLevel (Env)
open TemporalDense
variable {S α β : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {k : Nat} {v : V} {vs xs ys acc : List V}
  {r : Host} {strict : Bool} {c : Context} {p : TemporalMatrix.Program}
  {e f g : Env} {s : Slot} {msg : Message} {target : Object}

abbrev Builder (α β S : Type) := α → Entry β → Plan S

def Builds (build : Builder α β S) (act : Calendars → TemporalMatrix.Eval α β S) : Prop :=
  ∀ x y w a t b, Pass (build x y) w a t b ↔ act a x w y t ∧ b = a

def make (build : Builder α β S) : List α → List (Entry β) → Plan S
  | [],[] => skip
  | x::xs,y::ys => seq (build x y) (make build xs ys)
  | [],_::_ => abort
  | _::_,[] => abort

variable {build : Builder α β S} {act : Calendars → TemporalMatrix.Eval α β S}
  {as₁ as₂ : List α} {bs₁ bs₂ : List (Entry β)}

theorem make_iff (ok : Builds build act) :
    Pass (make build as₁ bs₁) w a t b ↔ TemporalMatrix.Make (act a) as₁ w bs₁ t ∧ b = a := by
  induction as₁ generalizing w bs₁ with
  | nil =>
    cases bs₁ with
    | nil =>
      rw [make,skip_iff]
      constructor
      · rintro ⟨rfl,eq⟩; exact ⟨.done,eq⟩
      · rintro ⟨h,eq⟩; cases h; exact ⟨rfl,eq⟩
    | cons =>
      rw [make,abort_iff]
      exact ⟨False.elim,fun ⟨h,_⟩ => nomatch h⟩
  | cons x xs ih =>
    cases bs₁ with
    | nil =>
      rw [make,abort_iff]
      exact ⟨False.elim,fun ⟨h,_⟩ => nomatch h⟩
    | cons y ys =>
      rw [make,seq_iff]
      constructor
      · rintro ⟨m,l,first,rest⟩
        obtain ⟨yes,rfl⟩ := (ok _ _ _ _ _ _).mp first
        obtain ⟨tail,eq⟩ := ih.mp rest
        exact ⟨.step yes tail,eq⟩
      · rintro ⟨h,eq⟩
        cases h with
        | step yes tail => exact ⟨_,_,(ok _ _ _ _ _ _).mpr ⟨yes,rfl⟩,ih.mpr ⟨tail,eq⟩⟩

theorem make_append (cut : as₁.length = bs₁.length) :
    Pass (make build (as₁ ++ as₂) (bs₁ ++ bs₂)) w a t b ↔
      ∃ m l, Pass (make build as₁ bs₁) w a m l ∧ Pass (make build as₂ bs₂) m l t b := by
  induction as₁ generalizing w a bs₁ with
  | nil =>
    cases bs₁ with
    | cons => contradiction
    | nil =>
      rw [List.nil_append,List.nil_append,make]
      constructor
      · exact fun h => ⟨w,a,skip_iff.mpr ⟨rfl,rfl⟩,h⟩
      · rintro ⟨m,l,first,rest⟩
        obtain ⟨rfl,rfl⟩ := skip_iff.mp first
        exact rest
  | cons x xs ih =>
    cases bs₁ with
    | nil => contradiction
    | cons y ys =>
      rw [List.cons_append,List.cons_append,make,seq_iff,make]
      have size := Nat.succ.inj cut
      constructor
      · rintro ⟨u,d,one,more⟩
        obtain ⟨m,l,pre,post⟩ := (ih size).mp more
        exact ⟨m,l,seq_iff.mpr ⟨u,d,one,pre⟩,post⟩
      · rintro ⟨m,l,pre,post⟩
        obtain ⟨u,d,one,more⟩ := seq_iff.mp pre
        exact ⟨u,d,one,(ih size).mpr ⟨m,l,more,post⟩⟩

def literal (r : Host) (build : Builder α β S) (xs : List α) (ys : List (Entry β))
    (i : ObjectId) : Plan S :=
  seq (make build xs ys) (array r.prior (ys.map Entry.cell) i)

theorem literal_iff (ok : Builds build act) :
    Pass (literal r build as₁ bs₁ i) w a t b ↔
      TemporalMatrix.Literal r (act a) as₁ w bs₁ i t ∧ b = a := by
  rw [literal,seq_iff]
  constructor
  · rintro ⟨m,l,first,rest⟩
    obtain ⟨yes,rfl⟩ := (make_iff ok).mp first
    obtain ⟨last,eq⟩ := array_iff.mp rest
    exact ⟨⟨m,yes,last⟩,eq⟩
  · rintro ⟨⟨m,yes,last⟩,eq⟩
    exact ⟨m,_,(make_iff ok).mpr ⟨yes,rfl⟩,array_iff.mpr ⟨last,eq⟩⟩

end JsProof.Test262.TemporalMatrixComposition

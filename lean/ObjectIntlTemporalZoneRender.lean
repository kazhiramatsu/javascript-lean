import ObjectIntlTemporalZoneFields

/-!
Use two out-of-band symbols in expected values until the helper lookups
complete. Literal source text is separately required to contain UTF-16
units only. A substituted value is inserted as a whole without rescanning.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalZone
open Values (Text)
open DatePlain (Shape)
open Options (ascii)
open NumberSpan (Origin Item)

open TemporalWall (render)

def codes : Gaps := ⟨[65536],[65537]⟩

def fill (g : Gaps) : Text → Text
  | [] => []
  | c::cs =>
    if c = 65536 then g.period ++ fill g cs
    else if c = 65537 then g.between ++ fill g cs
    else c :: fill g cs

def expand (g : Gaps) (v : Text) :=
  if v = [65536] then g.period
  else if v = [65537] then g.between
  else fill g v

theorem expand_fill (g v) : expand g v = fill g v := by
  unfold expand
  split
  · subst v
    exact (List.append_nil g.period).symm
  split
  · subst v
    exact (List.append_nil g.between).symm
  · rfl

def subst (g : Gaps) (x : Item) : Item := {x with value:=expand g x.value}

theorem append (g xs ys) : fill g (xs ++ ys) = fill g xs ++ fill g ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,fill,fill,ih]
    split
    · rw [List.append_assoc]
    split
    · rw [List.append_assoc]
    · rfl

theorem string (g xs) :
    fill g (render xs) = render (xs.map (subst g)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [render,append,ih,List.map_cons,render]
    rw [← expand_fill]
    rfl

def selectedGaps (g : Gaps) (r : Bool) : Gaps :=
  ⟨g.period,if r then g.between else []⟩

theorem records (g r a) :
    (rows codes r a).map (subst (selectedGaps g r)) = rows g r a := by
  rcases a with ⟨s,b⟩
  cases r <;> cases s <;> cases b <;> rfl

theorem outputs (g r a) :
    fill (selectedGaps g r) (render (rows codes r a)) = render (rows g r a) := by
  rw [string,records]

end JsProof.Objects.Intl.TemporalZone

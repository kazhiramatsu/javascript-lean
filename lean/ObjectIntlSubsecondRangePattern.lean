import ObjectIntlSubsecondRangePolicy
import ObjectIntlSubsecondRangeZip
import ObjectIntlSubsecondParts

/-!
An implementation-dependent range pattern conditional on the first
shared literal discovered by the source. Keep start, separator and end
distinct until the final render. The proof works for arbitrary UTF-16
separator text.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Subsecond.Range
open NumberSpan (Item mark render Origin)
open Options (ascii)
open Sign (Parts)
open Values (Text)

inductive Fragment where
  | text (value : Text)
  | separator
  deriving Repr, Lean.ToExpr, DecidableEq

def Fragment.value (sep : Text) : Fragment → Text
  | .text t => t
  | .separator => sep

structure Cell where
  kind : Text
  value : Fragment
  origin : Origin
  deriving Repr, Lean.ToExpr, DecidableEq

def Cell.apply (sep : Text) (c : Cell) : Item := ⟨c.kind,c.value.value sep,c.origin⟩
def tag (o : Origin) (ps : Parts) : List Cell := ps.map fun (k,t) => ⟨k,.text t,o⟩
def middle : Cell := ⟨ascii "literal",.separator,.shared⟩
def rows (x y : Stamp) (s : Setting) :=
  if collapse x y s then tag .shared (splitAt x s)
  else tag .start (splitAt x s) ++ middle :: tag .finish (splitAt y s)

def actual (r : DateCollapse.Policy) (x y : Stamp) (s : Setting) (sep : Text) :=
  if DateCollapse.collapses r x.civil y.civil then mark .shared (splitAt x s)
  else mark .start (splitAt x s) ++ ⟨ascii "literal",sep,.shared⟩ :: mark .finish (splitAt y s)

theorem tagged (o : Origin) (ps : Parts) (sep : Text) :
    (tag o ps).map (Cell.apply sep) = mark o ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (List.cons ⟨p.1,p.2,o⟩) ih

theorem pattern {s : Setting} {r : DateCollapse.Policy} (fit : PolicyFits r s) (x y sep) :
    actual r x y s sep = (rows x y s).map (Cell.apply sep) := by
  rw [actual,selected fit,rows]
  split
  · exact (tagged ..).symm
  · rw [List.map_append,List.map_cons,tagged,tagged];rfl

theorem fitSize {s : Setting} {r : DateCollapse.Policy} (fit : PolicyFits r s) (x y sep) :
    (actual r x y s sep).length ≤ Arrays.maxLength := by
  rw [pattern fit, List.length_map, rows]
  split
  · rw [tag,List.length_map];exact small x s
  · rw [List.length_append,List.length_cons,tag,tag,List.length_map,List.length_map,size,size]
    split <;> decide

theorem rangeZip {s : Setting} {r : DateCollapse.Policy} (fit : PolicyFits r s) (x y sep) :
    Zipped (actual r x y s sep) := zipped (fitSize fit ..)

inductive Message where
  | once (value : Text)
  | twice (left right : Text)
  deriving Lean.ToExpr, DecidableEq, Repr

def Message.apply (sep : Text) : Message → Text
  | .once t => t
  | .twice a b => a ++ sep ++ b

def message (x y : Stamp) (s : Setting) :=
  if collapse x y s then Message.once (stringify x s)
  else .twice (stringify x s) (stringify y s)

theorem append (ps qs) : render (ps ++ qs) = render ps ++ render qs := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change p.value ++ render (ps ++ qs) = (p.value ++ render ps) ++ _
    rw [ih,List.append_assoc]

theorem marked (o : Origin) (ps : Parts) :
    render (mark o ps) = NumberRebuild.formatted ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (List.append p.2) ih

theorem rendered {s : Setting} {r : DateCollapse.Policy} (fit : PolicyFits r s) (x y sep) :
    render (actual r x y s sep) = (message x y s).apply sep := by
  rw [actual,selected fit,message]
  split
  · exact marked ..
  · rw [append,marked]
    change stringify x s ++ (sep ++ render (mark .finish (splitAt y s))) =
      stringify x s ++ sep ++ stringify y s
    rw [marked,List.append_assoc];rfl

end JsProof.Objects.Intl.Subsecond.Range

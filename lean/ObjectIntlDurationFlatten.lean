import ObjectIntlDurationElements
import ObjectIntlDurationLayout

/-!
Reconstruct the duration parts by indexing the original blocks on the specification side and shifting a mutable list on the helper side. Literal list separators carry no unit. Each block is consumed exactly once even with repeated equal display strings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Render
open Values (Text)
open Options (ascii)

structure DisplayPart where
  kind : Text
  value : Text
  unit : Option Text
  deriving Repr, DecidableEq

abbrev Bucket := List DisplayPart
def literal (s : Text) : DisplayPart := ⟨ascii "literal",s,none⟩

def index (xs : List Bucket) : Nat → ListParts.Parts → Bucket
  | _,[] => []
  | i,.literal s::rest => literal s :: index xs i rest
  | i,.element _::rest => (xs.drop i).headD [] ++ index xs (i+1) rest

def shift : List Bucket → ListParts.Parts → Bucket
  | _,[] => []
  | xs,.literal s::rest => literal s :: shift xs rest
  | xs,.element _::rest => xs.headD [] ++ shift xs.tail rest

theorem index_shift (xs : List Bucket) (i : Nat) (ps : ListParts.Parts) :
    index xs i ps = shift (xs.drop i) ps := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | literal => exact congrArg (_ :: ·) (ih i)
    | element =>
      rw [index,shift,ih]
      have tail : (xs.drop i).tail = xs.drop (i+1) := by
        rw [← List.drop_one,List.drop_drop]
      rw [tail]

inductive Consumed : List Bucket → ListParts.Parts → Bucket → Prop where
  | done : Consumed [] [] []
  | separator : Consumed xs ps out → Consumed xs (.literal s::ps) (literal s::out)
  | element : Consumed xs ps out → Consumed (x::xs) (.element s::ps) (x++out)

theorem consumed (xs : List Bucket) (ps : ListParts.Parts) (hit : count ps = xs.length) :
    Consumed xs ps (shift xs ps) := by
  induction ps generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .done
    | cons => cases hit
  | cons p ps ih =>
    cases p with
    | literal => exact .separator (ih _ hit)
    | element =>
      cases xs with
      | nil => cases hit
      | cons x xs => exact .element (ih xs (Nat.succ.inj hit))

def render (xs : Bucket) := xs.flatMap DisplayPart.value

def join (xs : Bucket) := xs.foldl (fun acc p => acc ++ p.value) []

theorem render_join (xs : Bucket) : render xs = join xs := by
  have gen : ∀ acc : Text, xs.foldl (fun a p => a ++ p.value) acc = acc ++ render xs := by
    induction xs with
    | nil => exact fun acc => (List.append_nil _).symm
    | cons x xs ih =>
      intro acc
      rw [List.foldl_cons,ih,List.append_assoc]
      rfl
  exact (gen []).symm

end JsProof.Objects.Intl.Duration.Render

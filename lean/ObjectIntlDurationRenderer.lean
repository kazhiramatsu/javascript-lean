import ObjectIntlDurationFlatten

/-!
Take lower-level number partitions and list templates as parameters for a common locale. Quantification is over every such environment, including different literal sequences and reordered list placeholders. Nothing assumes a DurationFormat result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Render
open Values (Text)

structure NumberPart where
  kind : Text
  value : Text

structure Environment where
  number : NumberCall → List NumberPart
  nonempty : ∀ n, number n ≠ []
  list : Styles.Form → ListParts.Select

def write (e : Environment) : Piece → Bucket
  | .separator t => [literal t]
  | .number n => (e.number n).map fun p => ⟨p.kind,p.value,some n.unit⟩

theorem writes (e : Environment) (p : Piece) : write e p ≠ [] := by
  cases p with
  | separator => intro eq;cases eq
  | number n =>
    cases h : e.number n with
    | nil => exact (e.nonempty n h).elim
    | cons => rw [write,h];intro eq;cases eq

def push (e : Environment) (acc : Bucket) : Piece → Bucket
  | .separator t => acc ++ [literal t]
  | .number n => (e.number n).foldl
      (fun xs p => xs ++ [DisplayPart.mk p.kind p.value (some n.unit)]) acc

theorem push_write (e : Environment) (p : Piece) (acc : Bucket) :
    push e acc p = acc ++ write e p := by
  cases p with
  | separator => rfl
  | number n =>
    rw [write,push]
    induction e.number n generalizing acc with
    | nil => exact (List.append_nil _).symm
    | cons x xs ih =>
      rw [List.foldl_cons,ih,List.append_assoc]
      rfl

theorem same_map {α β : Type} {f g : α → β} (xs : List α) (eq : ∀ x, f x = g x) :
    xs.map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.map_cons,eq,ih]

def buckets (e : Environment) (p : Plan) := p.blocks.map (fun g => g.flatMap (write e))

def appended (e : Environment) (p : Plan) :=
  p.blocks.map fun g => g.foldl (push e) []

theorem buckets_appended (e : Environment) (p : Plan) :
    buckets e p = appended e p := by
  have all (g : Group) (acc : Bucket) :
      g.foldl (push e) acc = acc ++ g.flatMap (write e) := by
    induction g generalizing acc with
    | nil => exact (List.append_nil _).symm
    | cons p ps ih =>
      rw [List.foldl_cons,ih,push_write,List.append_assoc]
      rfl
  exact same_map _ (fun g => (all g []).symm)

def list (e : Environment) (p : Plan) :=
  ListParts.parts (e.list p.style) true ((buckets e p).map render)

def Spec.parts (e : Environment) (p : Plan) := index (buckets e p) 0 (list e p)
def Helper.parts (e : Environment) (p : Plan) :=
  shift (appended e p) (ListParts.parts (e.list p.style) true ((appended e p).map join))

theorem expansion (e : Environment) (p : Plan) :
    Consumed (buckets e p) (list e p) (Spec.parts e p) ∧ Spec.parts e p = Helper.parts e p := by
  have size : count (list e p) = (buckets e p).length := by
    rw [list,count_parts,List.length_map]
  rw [Spec.parts,index_shift,List.drop_zero]
  refine ⟨consumed _ _ size,?_⟩
  have text : (buckets e p).map render = (buckets e p).map join :=
    same_map _ render_join
  rw [Helper.parts,← buckets_appended,list,text]

end JsProof.Objects.Intl.Duration.Render

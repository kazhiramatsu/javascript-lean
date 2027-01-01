import FlowLinearIsolate
import FlowSeries
import Test262AsyncSpreadCopy

/-!
Copy one enumerated own key or one dense array element at a time.
Missing keys block a plan. Overwriting a key retains its original
position, and a partially built target survives the next spread.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncSpreadComposition
open AsyncSpread
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

open Values (Datum)

def field (src : Fields) (k : AsyncSpread.Key) : Code Fields Unit :=
  .read fun dest => fetch (src.get k) fun value => .write (dest.put ⟨k,value⟩) (.done ())

def fields (src : Fields) := Flow.Series.compile (field src)

def element (x : Datum) : Code (List Datum) Unit :=
  .read fun target => .write (target ++ [x]) (.done ())

def elements := Flow.Series.compile element

theorem fields_eq (src dest : Fields) (xs : List AsyncSpread.Key) :
    effect (fields src xs) dest = (copyKeys src dest xs).map (Prod.mk ()) := by
  unfold fields
  induction xs generalizing dest with
  | nil => rfl
  | cons k rest ih =>
    rw [Flow.Series.compile,Flow.Linear.sequence,field,effect,copyKeys]
    rcases src.get k with _|v
    · rfl
    · exact ih (dest.put ⟨k,v⟩)

theorem fields_append {src s t : Fields} {xs ys : List AsyncSpread.Key} :
    Runs machine (fields src (xs ++ ys)) s () t ↔
      ∃ u, Runs machine (fields src xs) s () u ∧ Runs machine (fields src ys) u () t :=
  Flow.Series.append

theorem elements_eq (dest xs : List Datum) :
    effect (elements xs) dest = some ((),collect dest xs) := by
  unfold elements
  induction xs generalizing dest with
  | nil => rfl
  | cons x xs ih =>
    rw [Flow.Series.compile,Flow.Linear.sequence]
    exact ih (dest ++ [x])

theorem elements_append {s t xs ys : List Datum} :
    Runs machine (elements (xs ++ ys)) s () t ↔
      ∃ u, Runs machine (elements xs) s () u ∧ Runs machine (elements ys) u () t :=
  Flow.Series.append

def copy (v : Item) : Code Content Unit :=
  .read fun target =>
    match target,v with
    | .array acc,.reference _ (.array xs) =>
        (isolate acc (elements xs)).bind fun result => .write (.array result.2) (.done ())
    | .record dest,.reference _ (.record src) =>
        (isolate dest (fields src src.order)).bind fun result => .write (.record result.2) (.done ())
    | _,_ => .blocked "unsupported spread operand"

theorem copy_eq (acc : Content) (v : Item) :
    effect (copy v) acc = (spread acc v).map (Prod.mk ()) := by
  cases v with
  | scalar => cases acc <;> rfl
  | reference id obj =>
    cases acc <;> cases obj
    · rw [copy,effect,Flow.Linear.sequence,Flow.Linear.isolate_eq,elements_eq]
      rfl
    · rfl
    · rfl
    · rw [copy,effect,Flow.Linear.sequence,Flow.Linear.isolate_eq,fields_eq,spread]
      rename_i dest src
      cases copyKeys src dest src.order <;> rfl

theorem copy_iff {v : Item} {s t : Content} :
    Runs machine (copy v) s () t ↔ spread s v = some t := by
  rw [Flow.Linear.runs_iff,copy_eq]
  cases spread s v with
  | none => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩
  | some _ => constructor <;> intro h <;> cases h <;> rfl

theorem dense (id : Nat) (acc xs : List Datum) :
    Runs machine (copy (.reference id (.array xs))) (.array acc) () (.array (acc ++ xs)) :=
  copy_iff.mpr (spread_array id xs acc)

theorem put_once (id : Nat) (f : Field) (dest : Fields) :
    Runs machine (copy (.reference id (.record (one f)))) (.record dest) () (.record (dest.put f)) :=
  copy_iff.mpr (spread_one id f dest)

end JsProof.Test262.AsyncSpreadComposition

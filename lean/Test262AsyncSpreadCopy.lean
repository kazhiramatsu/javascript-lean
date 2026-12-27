import Test262AsyncSpreadData

/-!
Copy only the admitted own data fields. An update retains the first insertion position. Array accumulation copies the synchronous iterator's next value in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncSpread
open Values (Datum)

def Fields.get (s : Fields) : Key → Option Datum
  | .x => s.x
  | .y => s.y

def Fields.put (s : Fields) (f : Field) : Fields :=
  let order := if (s.get f.key).isSome then s.order else s.order ++ [f.key]
  match f.key with
  | .x => {s with x := some f.value, order}
  | .y => {s with y := some f.value, order}

def one (f : Field) : Fields := ({} : Fields).put f

def copyKeys (src dest : Fields) : List Key → Option Fields
  | [] => some dest
  | k :: rest => do
    let value ← src.get k
    copyKeys src (dest.put ⟨k,value⟩) rest

def collect (target : List Datum) : List Datum → List Datum
  | [] => target
  | x :: rest => collect (target ++ [x]) rest

def spread : Content → Item → Option Content
  | .array acc, .reference _ (.array xs) => some (.array (collect acc xs))
  | .record target, .reference _ (.record source) => do
    return .record (← copyKeys source target source.order)
  | _,_ => none

theorem put_read (s : Fields) (f : Field) (k : Key) :
    (s.put f).get k = (if f.key = k then some f.value else s.get k) := by
  rcases f with ⟨_|_,v⟩ <;> cases k <;> rfl

theorem keep_position (s : Fields) (f : Field) {v : Datum} (old : s.get f.key = some v) :
    (s.put f).order = s.order := by
  rcases f with ⟨_|_,v⟩ <;> rw [Fields.put,old] <;> rfl

theorem new_position (s : Fields) (f : Field) (absent : s.get f.key = none) :
    (s.put f).order = s.order ++ [f.key] := by
  rcases f with ⟨_|_,v⟩ <;> rw [Fields.put,absent] <;> rfl

theorem copy_one (src : Field) (dest : Fields) :
    copyKeys (one src) dest (one src).order = some (dest.put src) := by
  rcases src with ⟨_|_,value⟩ <;> rfl

theorem array_contents (xs acc : List Datum) : collect acc xs = acc ++ xs := by
  induction xs generalizing acc with
  | nil => exact (List.append_nil _).symm
  | cons x rest ih => rw [collect,ih,List.append_assoc]; rfl

theorem spread_array (id : Nat) (xs acc : List Datum) :
    spread (.array acc) (.reference id (.array xs)) = some (.array (acc ++ xs)) := by
  rw [spread,array_contents]

theorem spread_one (id : Nat) (src : Field) (dest : Fields) :
    spread (.record dest) (.reference id (.record (one src))) = some (.record (dest.put src)) := by
  rw [spread,copy_one]
  rfl

end JsProof.Test262.AsyncSpread

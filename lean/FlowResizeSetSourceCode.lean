import FlowResizeSetSourceAction
import FlowLinearPaired

/-! Apply the abstract range checks and construct the post-call row
in target-index order. Touched slots come from the captured source
column. Every other slot keeps its incoming value. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSetSource
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Species (big)
open Objects.Resizable (Block)
open Objects.DataViews (Bytes zeros)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResizeEdit (cell pack unpackCells)
open TypedRABSetSource (Row entries dst initial buffer combine offset toIndex)
open ByteConversions (Column)
open Flow.Linear (Code machine fetch fetch_runs require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e d : Element} {fixed le : Bool} {r : Region} {s : Buffer} {b u : Block}
  {h t : Bytes} {a w : Witness} {i : Nat} {x : Option Nat} {xs ys : Row} {vs : Column}
open TypedRABSetSource (Packet Command)
open IteratorRegrow (Views)
variable {table : Views} {p q : Packet} {op : Command} {ops : List Command}
open TypedRABSetSource (replaceAt move)
open TypedRABOrigin (column below values)
open Flow.Linear.Query (eval)
variable {fail : Bool} {j k : Nat}

def splice (ys : Row) (k : Nat) : Nat → Row → Code Unit Row
  | _,[] => .done []
  | j,x::xs =>
    let value := if j < k then x else if j-k < ys.length then cell ys (j-k) else x
    (splice ys k (j+1) xs).bind fun rest => .done (value :: rest)

theorem splice_eq (ys : Row) (k j : Nat) (xs : Row) :
    eval (splice ys k j xs) = some (replaceAt ys k j xs) := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    rw [splice,replaceAt]
    dsimp only
    rw [Flow.Linear.Query.bind,ih]
    rfl

def moveRow (r : Region) (s : Buffer) (xs : Row) (x : Option Nat) (fail : Bool) : Code Unit Row :=
  if toIndex x ≤ 10 then
    match r.length s.size with
    | none => if fail then .done xs else .blocked "unexpected bounds error"
    | some n =>
      if fail then .blocked "expected bounds error"
      else if below (column r s) n && decide (toIndex x+n ≤ xs.length) then
        splice (values (column r s) n) (toIndex x) 0 xs
      else .blocked "unsafe column or target overflow"
  else .blocked "unsupported offset"

theorem move_eq (r : Region) (s : Buffer) (xs : Row) (x : Option Nat) (fail : Bool) :
    eval (moveRow r s xs x fail) = move r s xs x fail := by
  unfold moveRow move
  by_cases allowed : toIndex x ≤ 10
  · rw [ite_eq_left allowed,ite_eq_left allowed]
    cases r.length s.size with
    | none => cases fail <;> rfl
    | some n =>
      cases fail with
      | true => rfl
      | false =>
        dsimp only [Bool.false_eq_true,ite_false]
        by_cases fit : (below (column r s) n && decide (toIndex x+n ≤ xs.length)) = true
        · rw [ite_eq_left fit,ite_eq_left fit];exact splice_eq _ _ _ _
        · rw [ite_eq_right fit,ite_eq_right fit];rfl
  · rw [ite_eq_right allowed,ite_eq_right allowed];rfl

def command (table : Views) (e : Element) : Command → Code Packet Unit
  | .update edit => .read fun p =>
    (Flow.Linear.isolate (unpackCells p.source) (ResizeOrigin.edit e edit)).bind fun out =>
      .write ⟨pack out.2,p.target⟩ (.done ())
  | .transfer name off fails => .read fun p =>
    (Flow.Linear.isolate () (moveRow (table.get name) (unpackCells p.source)
      p.target off fails)).bind fun out => .write ⟨p.source,out.1⟩ (.done ())
  | .check ys => .read fun p => require (p.target = ys) (.done ())

theorem command_ok (valid : Scene fixed e d le p b h)
    (act : Act table fixed e d le p b h op q u t)
    (result : TypedRABSetSource.step table p op = some q) :
    Runs machine (command table e op) p () q := by
  cases op with
  | update =>
    obtain ⟨v,ran,rfl,rfl⟩ := act
    exact .read (Runs.bind_iff.mpr ⟨_,_,Flow.Linear.isolate_iff.mpr
      ⟨ResizeOrigin.edited valid.1 ran,rfl⟩,.write .done⟩)
  | transfer =>
    obtain ⟨row,done,eq⟩ := Objects.Assign.map_some result
    subst q
    have computed := (move_eq _ _ _ _ _).trans done
    exact .read (Runs.bind_iff.mpr ⟨_,_,Flow.Linear.isolate_iff.mpr
      ⟨Flow.VM.execution_iff.mp (Flow.Linear.Query.trace.mpr computed),rfl⟩,.write .done⟩)
  | check ys =>
    rw [TypedRABSetSource.step] at result
    split at result
    · next eq =>
      cases result
      exact .read (require_iff.mpr ⟨eq,.done⟩)
    · cases result

end JsProof.Test262.ResizeSetSource

import Test262StringCallbackLogSetup

/-! Match successful compareArray by reading actual length and all
four own elements. The subject string in the expected row comes from
the explicit obj.toString() call after replacement. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCallbackLog
open Objects
open Values (Text)
open StringScripts (World)
open Strings.CallbackLog (bindThis)
open Assign (indexKey lengthKey)

structure Row where
  index : Nat
  query : Text
  position : Nat
  deriving Repr, Lean.ToExpr

def text (v : Text) := Objects.Value.primitive (.text v)
def number (n : Nat) := Objects.Value.primitive (.number (.ofNat n))

def display (h : World) (i : ObjectId) : Option (Text × World) := do
  let (.normal f,t) ← StringScripts.lookup h i Conversion.toStringKey | none
  let (.normal (.primitive (.text s)),u) ← StringScripts.call t f (.object i) [] | none
  return (s,u)

def Displayed (h : World) (i : ObjectId) (s : Text) (u : World) :=
  ∃ f t, Get StringScripts.getter h i Conversion.toStringKey (.object i) 3 (.normal f,t) ∧
    StringScripts.call t f (.object i) [] = some (.normal (text s),u)

theorem displayed (ok : display h i = some (s,u)) : Displayed h i s u := by
  obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next f t =>
    obtain ⟨_,called,finish⟩ := Assign.bind_some_iff.mp rest
    split at finish
    next => cases finish;exact ⟨f,t,StringScripts.lookup_iff.mp hit,called⟩
    next => cases finish
  next => cases rest

def field (h : World) (i : ObjectId) (k : Key) : Option Objects.Value := do
  let o ← h.node i
  let some (.data value _ _ _) := o.own k | none
  return value

def Reads (h : World) (i : ObjectId) (k : Key) (v : Objects.Value) :=
  Get StringScripts.getter h i k (.object i) 3 (.normal v,h)

theorem field_read (ok : field h i k = some v) : Reads h i k v := by
  obtain ⟨o,node,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next value _ _ _ hit =>
    cases rest
    exact ⟨_,.own node hit,.data⟩
  next => cases rest

def row (strict : Bool) (h : World) (s : Text) (r : Row) :=
  match field h log (indexKey r.index) with
  | some (.object i) =>
    decide (field h i lengthKey = some (number 4) ∧
      field h i (indexKey 0) = some (bindThis strict global) ∧
      field h i (indexKey 1) = some (text r.query) ∧
      field h i (indexKey 2) = some (number r.position) ∧
      field h i (indexKey 3) = some (text s))
  | _ => false

def RowMatched (strict : Bool) (h : World) (s : Text) (r : Row) :=
  ∃ i, Reads h log (indexKey r.index) (.object i) ∧ Reads h i lengthKey (number 4) ∧
    Reads h i (indexKey 0) (bindThis strict global) ∧
    Reads h i (indexKey 1) (text r.query) ∧ Reads h i (indexKey 2) (number r.position) ∧
    Reads h i (indexKey 3) (text s)

theorem matched (ok : row strict h s r = true) : RowMatched strict h s r := by
  unfold row at ok
  split at ok
  next i hit =>
    obtain ⟨len,a,b,c,d⟩ := of_decide_eq_true ok
    exact ⟨i,field_read hit,field_read len,field_read a,field_read b,field_read c,field_read d⟩
  next => cases ok

theorem matched_all {rows : List Row} (ok : rows.all (row strict h s) = true) :
    ∀ r, r ∈ rows → RowMatched strict h s r := by
  induction rows with
  | nil => intro _ no; cases no
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    intro x member
    cases member with
    | head => exact matched ok.1
    | tail _ rest => exact ih ok.2 x rest

end JsProof.Test262.StringCallbackLog

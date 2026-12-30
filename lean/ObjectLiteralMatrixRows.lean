import ObjectLiteralCursorReplace
import ObjectEnumerateRows

/-! Compile the data-property portion of a literal replacer table.
Each strict function gets its own closure identity. Keys that would
define a prototype, duplicate a field, or reorder as array indices
are excluded before applying the Object.entries rules. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralMatrix
open Values (Text Number)
open Strings
open Occurrence (At)
open Replacement (Matches expand)
open LiteralCallback (Body Fits)
open LiteralCursor (heap)
open Enumerate (Fields Rows Visible namesOf item create created)

structure Row where
  name : Text
  body : Body
  deriving DecidableEq, Repr, Lean.ToExpr

def fields : ObjectId → List Row → Fields
  | _,[] => []
  | id,r::rs => (r.name,.object id) :: fields (id+1) rs

def table (fs : Fields) : Object :=
  {prototype := some 14,
   properties := fs.map fun x => (.string x.1,.fresh x.2)}

def tableId := 16
def first := tableId + 1

def beginTable (rs : List Row) : List Object :=
  table (fields first rs) :: List.replicate rs.length LiteralCursor.function

def world (xs : List Object) := heap 0 xs ()

def data (v : Text) := allowed v && decide (v.length ≤ 64)

def safe : Body → Bool
  | .constant v => data v
  | .slice .. => true

def check (r : Row) : Bool :=
  safe r.body && decide (r.name = r.body.template) &&
  decide (r.name ≠ [95,95,112,114,111,116,111,95,95]) &&
  decide ((Key.string r.name).arrayIndex = none)

def exposed (fs : Fields) :=
  decide ((table fs).ownKeys = namesOf fs) &&
    fs.all (fun x => decide ((table fs).own (.string x.1) = some (.fresh x.2)))

def registered (rs : List Row) :=
  (rs.all check && decide (rs.length ≤ Arrays.maxLength)) && exposed (fields first rs)

variable {α : Type} {v : Text} {r : Row} {rs : List Row} {n : Nat}

theorem accepted {test : α → Bool} {xs : List α} {a : α}
    (all : xs.all test = true) (hit : a ∈ xs) : test a = true := by
  induction xs with
  | nil => cases hit
  | cons x xs ih =>
    obtain ⟨this,more⟩ := Bool.and_eq_true_iff.mp all
    cases hit with
    | head => exact this
    | tail _ ok => exact ih more ok

theorem sizes (rs : List Row) (id : ObjectId) : (fields id rs).length = rs.length := by
  induction rs generalizing id with
  | nil => rfl
  | cons r rs ih => exact congrArg Nat.succ (ih (id+1))

theorem fits (yes : data v = true) : Fits 64 v := by
  obtain ⟨ok,size⟩ := Bool.and_eq_true_iff.mp yes
  exact ⟨(allowed_iff.mp ok).1,of_decide_eq_true size⟩

structure Ready (r : Row) : Prop where
  body : r.body.Fits 64
  paired : r.name = r.body.template
  ordinary : r.name ≠ [95,95,112,114,111,116,111,95,95]
  nonindex : (Key.string r.name).arrayIndex = none

theorem ready (yes : check r = true) : Ready r := by
  obtain ⟨part,index⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨start,ordinary⟩ := Bool.and_eq_true_iff.mp part
  obtain ⟨ok,key⟩ := Bool.and_eq_true_iff.mp start
  refine ⟨?_,of_decide_eq_true key,of_decide_eq_true ordinary,of_decide_eq_true index⟩
  cases eq : r.body with
  | constant v => rw [eq] at ok;exact fits ok
  | slice _ _ => exact True.intro

structure Registered (rs : List Row) : Prop where
  each : ∀ r ∈ rs, Ready r
  small : (fields first rs).length ≤ Arrays.maxLength
  order : (table (fields first rs)).ownKeys = namesOf (fields first rs)
  visible : Visible (table (fields first rs)) (fields first rs)

theorem registration (ok : registered rs = true) : Registered rs := by
  obtain ⟨rows,keys⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨each,sz⟩ := Bool.and_eq_true_iff.mp rows
  obtain ⟨eq,vis⟩ := Bool.and_eq_true_iff.mp keys
  exact ⟨fun _ h => ready (accepted each h),by rw [sizes];exact of_decide_eq_true sz,
    of_decide_eq_true eq,fun x h => of_decide_eq_true (accepted (a := x) vis h)⟩

end JsProof.Objects.LiteralMatrix

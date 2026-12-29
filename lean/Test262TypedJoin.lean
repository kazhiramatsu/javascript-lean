import Test262TypedJoinRead

/-!
Every checked comparison uses the typed array's actual byte-decoded
slots, with both endiannesses and the complete mutable helper roster.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedSpecies (Input original)
open TypedWindow (Roster roster)
open TypedArrays.Join (Joined)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed Sequence sequence)

open TypedWindow (Event Memory)
open TypedArrayBrands (Entry resolve)

def method : Entry := ⟨16,.prototype,"join",1,.validate⟩

theorem lookup (l : Layout) (cap : TypedArrays.Capacity) :
    TypedRange.Lookup "join" method l cap := by
  have found : resolve .prototype "join" = some method := rfl
  exact ⟨(TypedArrayStates.inherited_method found l cap []).1,
    fun xs => (TypedArrayStates.inherited_method found l cap xs).2⟩

def Row.check (cells : Column) : Row → Bool
  | .normal d s =>
    match delimiter d with
    | some (.normal sep,_) => decide (fold sep 0 [] cells = some s)
    | _ => false
  | .throwing | .symbol => true

def Executed (a : Snapshot) (d : Separator) (out : Outcome (List Event) Text) :=
  Joined (ops (convert d) a) a.record (initial d) (argument d) out

def Observed (a : Snapshot) : Row → Prop
  | .normal d s => ∃ sep t, delimiter d = some (.normal sep,t) ∧ Executed a d (.normal s,t)
  | .throwing => Executed a .throwing (thrown Text)
  | .symbol => Executed a .symbol (.typeError,initial .symbol)

theorem observed {a : Snapshot} {xs : Column} {r : Row}
    (size : a.record.length = some xs.length)
    (indexed : Indexed a.record a.little a.bytes xs)
    (checked : Row.check xs r = true) : Observed a r := by
  cases r with
  | normal d s =>
    cases hit : delimiter d with
    | none => rw [Row.check,hit] at checked;cases checked
    | some result =>
      rw [Row.check,hit] at checked
      obtain ⟨status,t⟩ := result
      cases status with
      | normal sep =>
        exact ⟨sep,t,hit,joined size indexed hit (of_decide_eq_true checked)⟩
      | _ => cases checked
  | symbol => exact symbol size
  | throwing => exact fails size

theorem indexed {a : Input} {e : Element} {f : Factory} {le : Bool} {mem : Bytes}
    (small : a.cells.length ≤ 10) (ready : TypedArrayIndex.Prepared a.sample e f le mem) :
    Indexed (a.sample.record e f) le mem a.cells :=
  TypedRange.indexed ready.length small (fun i _ hit => ready.liveValue rfl i hit)

def verify (p : Program) :=
  !p.rows.isEmpty && (p.input.sample.check && decide (p.input.cells.length ≤ 10)) &&
    p.rows.all (Row.check p.input.cells)

structure Visit (p : Program) (e : Element) (f : Factory) : Prop where
  lookup : TypedRange.Lookup "join" method (p.input.sample.request.layout e f)
    (p.input.sample.record e f).capacity
  run : ∀ le, ∃ mem, TypedArrayIndex.Prepared p.input.sample e f le mem ∧
    Sequence (Observed (p.input.sample.snapshot e f le mem)) p.rows

structure Passed (p : Program) : Prop where
  nonempty : p.rows ≠ []
  run : Roster p.input.family (Visit p)

theorem visit {p : Program} {e : Element} {f : Factory} {half : Bool} {flags : Features}
    (ok : verify p = true) (kind : e ∈ p.input.family.elements half)
    (maker : f ∈ factories .mutable flags) : Visit p e f := by
  obtain ⟨first,calls⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,checks⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨input,small⟩ := Bool.and_eq_true_iff.mp checks
  refine ⟨lookup _ _,fun le => ?_⟩
  obtain ⟨mem,ready⟩ := TypedArrayIndex.prepared (flags:=flags) (half:=half)
    (k:=e) (f:=f) input kind maker le
  refine ⟨mem,ready,sequence (fun r hit => ?_)⟩
  exact observed (xs:=p.input.cells) ready.length (indexed (of_decide_eq_true small) ready)
    ((checked_all _ _).mp calls r hit)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  refine ⟨?_,roster (fun _ _ _ kind _ maker => visit ok kind maker)⟩
  intro empty
  rw [verify,empty] at ok
  cases ok

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedJoin

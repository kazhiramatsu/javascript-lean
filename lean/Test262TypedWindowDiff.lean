import Test262TypedWindowDiffString

/-!
The compareArray arguments and diagnostic string are both evaluated
before each assertion. Each successful message operand carries an exact
join witness and a bound for all the surrounding text segments.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowDiff
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Window (Method Request Span Bound)
open TypedArrays.Species (Arguments Produced Sufficient)
open TypedSpecies (Input original resultId sourceBuffer outputBuffer selection)
open TypedSpeciesDefault (fresh returned produced)

open TypedWindow (Row Observed output post rebase Roster roster)
open TypedArrayInstances (Getter)
open TypedArrayStates (target)
open TypedArrayFamily (projection address)
open TypedWindow (Event Memory)
open TypedArrays.Join (Joined)
open TypedWindowSizes (Length layout)

def small (r : Row) :=
  match TypedJoin.fold [44] 0 [] r.expected with
  | some s => decide (s.length ≤ 4096)
  | none => false

def verify (p : Program) := TypedWindow.verify p.base && p.rows.all small

def Fits (s : Text) := ∀ x y z : Text, x.length ≤ 4096 → y.length ≤ 4096 → z.length ≤ 4096 →
  ∃ a b c, ArrayJoin.append x y = some a ∧ ArrayJoin.append a s = some b ∧
    ArrayJoin.append b z = some c

theorem fits {s : Text} (bound : s.length ≤ 4096) : Fits s := by
  intro x y z left mid right
  have n := Nat.add_le_add left mid
  have m := Nat.add_le_add n bound
  refine ⟨x ++ y,x ++ y ++ s,x ++ y ++ s ++ z,ArrayJoin.append_iff.mpr ⟨?_,rfl⟩,
    ArrayJoin.append_iff.mpr ⟨?_,rfl⟩,ArrayJoin.append_iff.mpr ⟨?_,rfl⟩⟩
  · exact Nat.le_trans n (by decide)
  · rw [List.length_append]
    exact Nat.le_trans m (by decide)
  · rw [List.length_append,List.length_append]
    exact Nat.le_trans (Nat.add_le_add m right) (by decide)

def Conveyed (a : Snapshot) :=
  a.record.id = resultId ∧ StringLookup (layout a.record) ∧
    TypedRange.Lookup "join" TypedJoin.method (layout a.record) a.record.capacity ∧
    ∃ s, TypedJoin.Executed a undefinedSep (.normal s,h0) ∧
      ArrayJoin.Stringifies (dispatch a) h0 receiver (.normal (string s),h0) ∧
      Conversion.Exotic.Converts (coercion a) Symbols.Constant.toPrimitive.id
        h0 none receiver (.normal (string s),h0) ∧ Fits s

theorem conveyed {a : Snapshot} {r : Row} (same : a.record.id = resultId)
    (size : a.record.length = some r.expected.length) (checked : small r = true)
    (read : TypedRange.Indexed a.record a.little a.bytes r.expected) : Conveyed a := by
  cases hit : TypedJoin.fold [44] 0 [] r.expected with
  | none => rw [small,hit] at checked;cases checked
  | some s =>
    rw [small,hit] at checked
    have done := TypedJoin.joined (a:=a) (d:=undefinedSep) (t:=h0) size read rfl hit
    have used := stringify done
    exact ⟨same,lookup _,TypedJoin.lookup _ _,s,done,used,coerced used,fits (of_decide_eq_true checked)⟩

def RowDone (p : Program) (e : Element) (f : Factory) (le : Bool)
    (mem : Bytes) (r : Row) :=
  let w := original p.input e f
  ∃ cut t, Observed p.input e f le mem .absent r cut t ∧
    Length (output w cut r.request.method) r.expected.length ∧
    Conveyed ⟨output w cut r.request.method,le,post w cut (rebase mem) r.request.method⟩

structure Passed (p : Program) : Prop where
  nonempty : p.rows ≠ []
  run : Roster p.input.family (fun e f => ∀ le, ∃ mem,
    TypedArrayIndex.Prepared p.input.sample e f le mem ∧
      TypedRange.Sequence (RowDone p e f le mem) p.rows)

theorem checkedRows {p : Program} {e : Element} {f : Factory} {le : Bool}
    {mem : Bytes} {rs : List Row} (legal : rs.all small = true)
    (ran : TypedRange.Sequence (TypedWindow.Successful p.input .absent e f le mem) rs) :
    TypedRange.Sequence (RowDone p e f le mem) rs := by
  induction ran with
  | done => exact .done
  | @next r rs head _ ih =>
    obtain ⟨limit,rest⟩ := Bool.and_eq_true_iff.mp legal
    obtain ⟨cut,t,observed⟩ := head
    refine .next ⟨cut,t,observed,TypedWindowSizes.length observed.size,
      conveyed (r:=r) ?_ observed.size limit observed.getIndex⟩ (ih rest)
    cases r.request.method <;> rfl

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨base,limits⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨nonempty,done⟩ := TypedWindow.verified base
  refine ⟨nonempty,TypedWindowSizes.refineRoster done (fun e f run le => ?_)⟩
  obtain ⟨mem,ready,seen⟩ := run le
  exact ⟨mem,ready,checkedRows limits seen⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedWindowDiff

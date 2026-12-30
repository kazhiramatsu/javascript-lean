import ObjectIntlCanonicalTrace
import ObjectArrayDenseTrace

/-!
Refinement of collect to the full traversal for an ordinary dense
literal of primitive language tags. No prototype getters participate.
Input and output lists may differ in length due to duplicate removal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Canonical
open Values (Text)
open ArrayCallback.Dense (base buffer data Suffix start)
open Locales (text present)
open ArraySearch (toLength truncate)

variable {S : Type}

def plain (call : Calls S) (strings : Strings.Ops S) (arrayProto rangeProto : ObjectId) : Ops S :=
  ⟨base call,strings,fun _ _ => none,arrayProto,rangeProto⟩

variable {h : Heap S} {i k arrayProto rangeProto : Nat} {xs : List Value}
  {proto : Option ObjectId} {seen raw result : Tags} {tag name : Text}

theorem primitive (ops : Ops S) (ok : canonical tag = some name) :
    render ops h (text tag) = some (.normal tag,h) := by
  have accepted : ops.strings.codec.asText (text tag) = some (.normal tag) := by
    change (if Strings.allowed tag then some (Completion.normal tag) else none) = _
    rw [(accepted ok).input]; rfl
  exact Strings.coerce_iff.mpr (.value (Conversion.Exotic.run_iff.mp (by rfl)) accepted)

theorem visits (call : Calls S) (strings : Strings.Ops S)
    (node : h.node i = some (buffer proto xs)) (small : xs.length ≤ Arrays.maxLength)
    (suff : Suffix xs k (raw.map text)) (ok : collect seen raw = some result) :
    Visited (plain call strings arrayProto rangeProto) i raw.length k seen h (.normal result,h) := by
  induction raw generalizing k seen with
  | nil => cases ok; rfl
  | cons x raw ih =>
    rw [collect] at ok
    cases cx : canonical x with
    | none => rw [cx] at ok; cases ok
    | some y =>
      rw [cx] at ok
      rw [List.map_cons] at suff
      obtain ⟨below,pos,rest⟩ := suff.next
      have read := present call node small below pos
      rw [List.length_cons,Visited]
      refine .normal ?_ (ih (seen:=add seen y) rest ok)
      refine .normal read.has ?_
      change Gets (plain call strings arrayProto rangeProto) i k seen h (.normal (add seen y),h)
      exact .normal read.get (.normal (primitive _ cx) (.addTag cx (accepted cx)))

theorem traverses (call : Calls S) (strings : Strings.Ops S)
    (node : h.node i = some (buffer proto (raw.map text))) (small : raw.length ≤ Arrays.maxLength)
    (ok : collect [] raw = some result) :
    Traversed (plain call strings arrayProto rangeProto) i h (.normal result,h) := by
  have size : (raw.map text).length ≤ Arrays.maxLength := by rw [List.length_map]; exact small
  have len := (data call node (key:=Assign.lengthKey) (x:=ArrayCallback.indexValue (raw.map text).length)
    (w:=true) (e:=false) (c:=false) rfl).2
  rw [List.length_map] at len
  have exactLength : toLength (truncate (.ofNat raw.length)) = raw.length :=
    ArraySearch.length_nat (Nat.le_trans small (by decide))
  have number : Strings.Coerced strings h (ArrayCallback.indexValue raw.length) .number
      strings.codec.asNumber (.normal (.ofNat raw.length),h) :=
    Strings.coerce_iff.mp (by rfl)
  refine .normal len (.normal number ?_)
  rw [exactLength]
  exact visits call strings node size (start _) ok

theorem dense (call : Calls S) (strings : Strings.Ops S)
    (node : h.node i = some (buffer proto (raw.map text))) (small : raw.length ≤ Arrays.maxLength)
    (ok : collect [] raw = some result) :
    collectInput (plain call strings arrayProto rangeProto) h (.object i) =
      some (.normal result,h) :=
  scan_iff.mpr (traverses call strings node small ok)

theorem one (call : Calls S) (strings : Strings.Ops S) (ok : collect [] [tag] = some result) :
    collectInput (plain call strings arrayProto rangeProto) h (text tag) =
      some (.normal result,(h.allocate (buffer (some arrayProto) [text tag])).2) :=
  scan_iff.mpr (traverses (raw:=[tag]) (proto:=some arrayProto) call strings
    (Heap.node_allocate h (buffer (some arrayProto) [text tag])) (by change 1 ≤ Arrays.maxLength; decide) ok)

end JsProof.Objects.Intl.Canonical

import ObjectLiteralReplaceResults

/-! Replace a capture-free global literal in two phases. All match
identities survive to the render pass. RegExpReplace.Rendered re-reads
their properties, applies GetSubstitution and returns the original suffix.
The result agrees with the string replacement rule for all templates. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralReplace
open Values (Text Number)
open RegExpCore (Pattern Code Hit initial Scanned)
open Strings
open Strings.Occurrence (At)
open Strings.Replacement (First Matches next)
open RegExpReplace (Current Rendered Painted)
open Outcome (Follows)
open Strings.Replacement (assemble gap)

def insert (a : Current) (s q template : Text) (i : Nat) : Current :=
  ⟨i + q.length,a.output ++ gap s a.offset i ++ Replacement.expand s q i template⟩

variable {S : Type} {ops : RegExpExec.Ops S} {box : RegExpReplace.Boxer S}
  {h t : Heap S} {proto id : ObjectId} {s q template text : Text} {a : Current}
  {is : List Nat} {ids : List ObjectId} {i start budget : Nat}

theorem painted (fuel : 0 < ops.fuel) (room : s.length < ArraySearch.limit)
    (valid : Text.Representable q) (atPos : At s q i) (notPast : a.offset ≤ i)
    (node : h.node id = some (RegExpCore.array proto s 0 (entry s q i))) :
    Painted ops box budget (.template template) s id a h
      (.normal (insert a s q template i),h) := by
  apply Follows.normal (extract fuel (Nat.le_of_lt room) valid atPos node
    (RegExpCore.entries (by decide) ..))
  apply Follows.normal (replacement ops box h s q template i)
  unfold Current.insert
  rw [ite_eq_left (show a.offset ≤ (record q i).position from notPast)]
  rfl

theorem rendered (fuel : 0 < ops.fuel) (room : s.length < ArraySearch.limit)
    (valid : Text.Representable q) (steps : Matches s q .all start is)
    (nodes : Present proto s h (is.map (entry s q)) ids) (low : a.offset ≤ start) :
    Rendered ops box budget (.template template) s ids a h
      (.normal (a.output ++ assemble s q template a.offset is),h) := by
  induction is generalizing ids start a with
  | nil => cases nodes; rfl
  | cons i rest ih =>
    cases steps with
    | more first tail =>
      cases nodes with
      | next node later =>
        apply Follows.normal (painted fuel room valid first.2.1 (Nat.le_trans low first.1) node)
        have done := ih (a := insert a s q template i) tail later
          (Replacement.progress q i).2
        change Rendered ops box budget _ _ _ _ _
          (.normal ((a.output ++ gap s a.offset i ++ Replacement.expand s q i template) ++
            assemble s q template (i+q.length) rest),h) at done
        rw [List.append_assoc,List.append_assoc] at done
        exact done

def Executed (ops : RegExpExec.Ops S) (box : RegExpReplace.Boxer S)
    (budget proto : Nat) (h : Heap S) (s q template text : Text) : Prop :=
  ∃ hits ids t, Visits s q 0 hits ∧ Stored proto s h hits ids t ∧
    Rendered ops box budget (.template template) s ids {} t (.normal text,t)

theorem execution_iff (fuel : 0 < ops.fuel) (room : s.length < ArraySearch.limit)
    (valid : Text.Representable q) :
    Executed ops box budget proto h s q template text ↔
      Replacement.Replaced .all s q template text := by
  have steps := Replacement.correct .all s q
  constructor
  · rintro ⟨hits,keys,stored,scan,make,finish⟩
    have eq := (trace_iff room).mp scan
    subst hits
    have expected := rendered (box := box) (budget := budget) (template := template)
      (a := {}) fuel room valid steps make.present (Nat.zero_le _)
    have same := (RegExpReplace.renderAll_iff.mpr expected).symm.trans
      (RegExpReplace.renderAll_iff.mpr finish)
    exact Replacement.apply_iff.mp (Completion.normal.inj (Prod.mk.inj (Option.some.inj same)).1)
  · intro ok
    obtain ⟨keys,stored,make⟩ := store proto s h (trace s q)
    rw [← Replacement.apply_iff.mpr ok]
    exact ⟨_,keys,stored,(trace_iff room).mpr rfl,make,
      rendered fuel room valid steps make.present (Nat.zero_le _)⟩

theorem matches_string (ops : RegExpExec.Ops S) (box : RegExpReplace.Boxer S)
    (budget proto : Nat) (h : Heap S) (template : Text) (fuel : 0 < ops.fuel)
    (room : s.length < ArraySearch.limit) (valid : Text.Representable q) :
    Executed ops box budget proto h s q template (Replacement.applyText .all s q template) :=
  (execution_iff fuel room valid).mpr (Replacement.apply_iff.mp rfl)

end JsProof.Objects.LiteralReplace

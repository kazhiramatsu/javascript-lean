import Test262IntlRoundMatrixRead
import Test262IntlRoundMatrixKeys
import Test262IntlRoundMatrixSpread
import Test262IntlRoundInputRun

/-!
All three loops are required, including all indexed expectations. Derive one
integer digit from the rounding proof with the real grouping option absent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRoundMatrix
open Values Objects


open IntlDecimalRound (Proven)
open IntlRoundInput (Group)
open Objects.Intl
open Objects.Intl.ResultTable (Good allowed admitted)

def group (m : Mode) (r : Row) : Group :=
  ⟨.own,r.bag ++ opt m,r.atMode m⟩

def groups (p : Program) : List Group :=
  p.map (group .more) ++ p.map (group .less) ++ p.map (group .auto)

def applyAll (p : Program) : IntlRoundInput.Program :=
  ⟨[.arab,.latn,.thai,.hanidec],groups p⟩

def copyAll (p : Program) := p.all fun r => spreads r.bag

def header (p : Program) := !p.isEmpty && allowed (keys p)

def verify (p : Program) := header p && copyAll p && IntlRoundInput.verify (applyAll p)

theorem included (m : Mode) {p : Program} {r} (inside : r ∈ p) :
    group m r ∈ (applyAll p).groups := by
  have lift {xs : List Row} (mem : r ∈ xs) : group m r ∈ xs.map (group m) := by
    induction mem with
    | head => exact .head _
    | tail _ _ ih => exact .tail _ ih
  change group m r ∈ p.map (group .more) ++ p.map (group .less) ++ p.map (group .auto)
  rw [List.mem_append,List.mem_append]
  cases m with
  | more => exact .inl (.inl (lift inside))
  | less => exact .inl (.inr (lift inside))
  | auto => exact .inr (lift inside)

structure Cell (r : Row) (m : Mode) (s : Round.Settings) : Prop where
  compared : Proven (group m r).suite s
  standard : s.ungrouped = false
  one : ∀ e, IntlDecimalRound.Required e → ∀ a,
    ∃ k ∈ IntlDecimalRound.locales, e.available k a = true ∧
      ∀ kv ∈ r.atMode m, ∃ out, Round.Formatted s kv.1 out ∧ out.code = kv.2 ∧
        out.body.whole.length = 1 ∧
        Round.rendered a (e.parts k a) out = Round.build a (e.parts k a) kv.2

theorem cell {r : Row} (m : Mode) {s : Round.Settings} (fromBag : Spread r.bag)
    (done : Proven (group m r).suite s) : Cell r m s := by
  have normal : s.ungrouped = false := by
    have miss :
        Round.grouping (Digits.Access.peek (origin (r.bag ++ opt m)) "useGrouping") =
          some s.ungrouped := done.resolved.grouping
    rw [fromBag.written,(fromBag.ignored m).2.1] at miss
    exact Option.some.inj miss.symm
  refine ⟨done,normal,?_⟩
  intro e valid a
  obtain ⟨k,inside,supported,data⟩ := done.coverage e valid a
  refine ⟨k,inside,supported,?_⟩
  intro kv hit
  obtain ⟨out,fmt,eq,same⟩ := data.values kv hit
  refine ⟨out,fmt,eq,?_,same⟩
  exact fmt.grouping.resolve_left (fun h => Bool.noConfusion (h.symm.trans normal))

structure Passed (p : Program) : Prop where
  nonempty : p ≠ []
  good : Good (keys p)
  outer : ∀ (h : Heap Unit) i, h.node i = some
    (ArrayCallback.Dense.buffer none (names.map Enumerate.spelling)) → Iterated h i names
  inner : KeyList (keys p)
  all : IntlRoundInput.Passed (applyAll p)
  complete : ∀ r ∈ p, Spread r.bag ∧ Reads (keys p) r.key ∧
    ∀ m : Mode, Reads names m.label ∧ ∃ s, Cell r m s

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,header,Bool.and_eq_true,copyAll,
    Values.checked_all] at ok
  have good := admitted ok.1.1.2
  have helper := IntlRoundInput.verified ok.2
  refine ⟨fun eq => ?_,good,fun _ _ => iterated modeNames,enumerated good,helper,?_⟩
  · have live := ok.1.1.1
    rw [eq] at live
    contradiction
  · intro r hit
    have sp := spread (ok.1.2 _ hit)
    refine ⟨sp,indexed (index hit),?_⟩
    intro m
    obtain ⟨s,done⟩ := (helper.inputs _ (included m hit)).format
    exact ⟨indexed (present m),s,cell m sp done⟩

end JsProof.Test262.IntlRoundMatrix

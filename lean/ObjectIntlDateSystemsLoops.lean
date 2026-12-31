import ObjectIntlDateSystemsFilter

/-!
Discovery by assigned options, indexOf and conditional push
are independent of the earlier extension filter. Keep every case
of the two-bit calendar availability mask.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateSystems
open Values (Text)
open Options (ascii field)
open Numeral (Catalog)
open CollatorRequested (Base appended fresh)
open CalendarChoice (Answer Result readback)
open Locales (text)
open SystemChoice (callback appendDistinct lastOther)
open ArrayCallback.DenseFilter (keep Filtered execute)

def names (d : Catalog) := (available d).map Kind.name
def includes (d : Catalog) (x : Kind) :=
  (items (available d)).any (ArraySearch.equal .includes (text x.name))

def direct (d : Catalog) (b : Base) := (names d).map fun x =>
  (result b d none (some x)).calendar

theorem kept {d : Catalog} {x : Text} (m : x ∈ names d) :
    d.supports x = true := by
  unfold names available order at m
  rw [List.filter_cons,List.filter_cons,List.filter_nil] at m
  cases first : d.supports Kind.gregory.name <;> cases second : d.supports Kind.chinese.name <;>
    rw [first,second] at m <;> simp only [Bool.false_eq_true,ite_true,ite_false,
      List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
  · exact m.symm ▸ second
  · exact m.symm ▸ first
  · rcases m with rfl|rfl
    · exact first
    · exact second

theorem discovered (d : Catalog) (b : Base) : direct d b = names d := by
  have all (xs : List Text) (ok : ∀ x ∈ xs, d.supports x = true) :
      (xs.map fun x => (result b d none (some x)).calendar) = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,show (result b d none (some x)).calendar = x from (Numeral.option_iff d b.tag x).mpr (ok _ (.head _)),
        ih (fun y mem => ok _ (.tail _ mem))]
  exact all _ fun _ m => kept m

theorem includes_iff (d : Catalog) (k : Kind) : includes d k = d.supports k.name := by
  unfold includes available order
  rw [List.filter_cons,List.filter_cons,List.filter_nil]
  cases k <;> cases d.supports Kind.gregory.name <;> cases d.supports Kind.chinese.name <;> rfl

theorem deduplicated (d : Catalog) (b : Base) :
    (direct d b).foldl appendDistinct [] = names d := by
  rw [discovered]
  unfold names available order
  rw [List.filter_cons,List.filter_cons,List.filter_nil]
  cases d.supports Kind.gregory.name <;> cases d.supports Kind.chinese.name <;> rfl

def bag (x : Text) := Options.Record.ordinary.put (field "calendar") (.fresh (text x))

theorem assignment (x : Text) (call : Calls Unit) :
    Set call (fresh Options.Record.ordinary) 1 (field "calendar") (text x) (.object 1) 2
      (.normal true, fresh (bag x)) ∧
    Get call (fresh (bag x)) 1 (field "calendar") (.object 1) 1
      (.normal (text x),fresh (bag x)) :=
  ⟨⟨none,.parent (o:=Options.Record.ordinary) rfl rfl rfl (.missing (o:={}) rfl rfl rfl),
      .absent (.create (o:=Options.Record.ordinary) rfl rfl rfl)⟩,
   ⟨_,.own (o:=bag x) rfl (Object.own_put _ _ _),.data⟩⟩


theorem both {d : Catalog} (x : d.supports Kind.gregory.name = true)
    (y : d.supports Kind.chinese.name = true) :
    lastOther (names d) Kind.chinese.name = some Kind.gregory.name ∧
    lastOther (names d) Kind.gregory.name = some Kind.chinese.name := by
  unfold names available order
  rw [List.filter_cons,List.filter_cons,List.filter_nil,x,y]
  exact ⟨rfl,rfl⟩

end JsProof.Objects.Intl.DateSystems

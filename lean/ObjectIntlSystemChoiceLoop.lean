import ObjectIntlSystemChoice

/-!
Tests use includes on the filtered array, deduplicate the second
discovery loop with indexOf, then pick the last value different from
the current one. Keep all four availability masks, including a host
on which no conflicting option can be selected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SystemChoice
open Values (Text)
open Options (ascii field)
open Numeral (Catalog resolve Readback readback)
open Locales (text)
open CollatorRequested (Base fresh)

def equal (x y : Text) := ArraySearch.equal .indexOf (text x) (text y)
def appendDistinct (xs : List Text) (x : Text) :=
  if ArraySearch.equal .indexOf (text x) .undef || xs.any (equal x)
  then xs else xs ++ [x]
def lastOther (ys : List Text) (x : Text) :=
  ys.foldl (fun k y => if equal y x then k else some y) none
def names (d : Catalog) := (available d).map Kind.name
def includes (d : Catalog) (x : Kind) :=
  (items (available d)).any (ArraySearch.equal .includes (text x.name))

def discovery (d : Catalog) (b : Base) := (names d).map fun x =>
  (resolve d ⟨b.tag,none,some x⟩).system

theorem kept {d : Catalog} {x : Text} (m : x ∈ names d) :
    d.supports x = true := by
  unfold names available choices at m
  rw [List.filter_cons,List.filter_cons,List.filter_nil] at m
  cases first : d.supports Kind.latin.name <;> cases second : d.supports Kind.arabic.name <;>
    rw [first,second] at m <;> simp only [Bool.false_eq_true,ite_true,ite_false,
      List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
  · exact m.symm ▸ second
  · exact m.symm ▸ first
  · rcases m with rfl|rfl
    · exact first
    · exact second

theorem discovered (d : Catalog) (b : Base) : discovery d b = names d := by
  have all (xs : List Text) (ok : ∀ x ∈ xs, d.supports x = true) :
      (xs.map fun x => (resolve d ⟨b.tag,none,some x⟩).system) = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,(Numeral.option_iff d b.tag x).mpr (ok _ (.head _)),
        ih (fun y mem => ok _ (.tail _ mem))]
  exact all _ fun _ m => kept m

theorem includes_iff (d : Catalog) (k : Kind) : includes d k = d.supports k.name := by
  unfold includes available choices
  rw [List.filter_cons,List.filter_cons,List.filter_nil]
  cases k <;> cases d.supports Kind.latin.name <;> cases d.supports Kind.arabic.name <;> rfl

theorem deduplicated (d : Catalog) (b : Base) :
    (discovery d b).foldl appendDistinct [] = names d := by
  rw [discovered]
  unfold names available choices
  rw [List.filter_cons,List.filter_cons,List.filter_nil]
  cases d.supports Kind.latin.name <;> cases d.supports Kind.arabic.name <;> rfl

def bag (x : Text) := Options.Record.ordinary.put (field "numberingSystem") (.fresh (text x))

theorem assignment (x : Text) (call : Calls Unit) :
    Set call (fresh Options.Record.ordinary) 1 (field "numberingSystem") (text x) (.object 1) 2
      (.normal true, fresh (bag x)) ∧
    Get call (fresh (bag x)) 1 (field "numberingSystem") (.object 1) 1
      (.normal (text x),fresh (bag x)) :=
  ⟨⟨none,.parent (o:=Options.Record.ordinary) rfl rfl rfl (.missing (o:={}) rfl rfl rfl),
      .absent (.create (o:=Options.Record.ordinary) rfl rfl rfl)⟩,
   ⟨_,.own (o:=bag x) rfl (Object.own_put _ _ _),.data⟩⟩

theorem override {d : Catalog} {x : Text} (ok : d.supports x = true)
    (b : Base) (e : Option Text) : (resolve d ⟨b.tag,e,some x⟩).system = x := by
  by_cases eq : x = (Numeral.stage d e).system
  · change (Numeral.revise d (Numeral.stage d e) (some x)).system = _
    rw [Numeral.revise,ite_eq_right (fun bad => bad.1 eq)]
    exact eq.symm
  · rw [Numeral.overriding ok b.tag e eq]

end JsProof.Objects.Intl.SystemChoice

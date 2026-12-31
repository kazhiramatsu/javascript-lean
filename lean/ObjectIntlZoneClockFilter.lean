import ObjectIntlZoneClockTime
import ObjectArrayDenseFilter

/-!
Project the short English layout onto five fresh part objects. Both
Array.prototype.filter calls run in sequence on the same array, allocate
separate arrays, and preserve the source and its part objects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ZoneClock
open Values (Text)
open Options (ascii field)
open ArrayCallback
open ArrayCallback.Dense (buffer)
open ArrayCallback.DenseFilter (Filtered)
def spelling (s : Text) := Value.primitive (.text s)

def ids : List Value := [.object 1,.object 2,.object 3,.object 4,.object 5]

def item (kind : String) (s : Text) : Object :=
  {prototype:=some 0,properties:=[(field "type",.fresh (spelling (ascii kind))),
    (field "value",.fresh (spelling s))]}

def parts (ms : Int) (a b p : Text) : Heap Unit :=
  ⟨[{},item "hour" (hourString ms),item "literal" a,item "minute" (minuteString ms),
    item "literal" b,item "dayPeriod" p,buffer none ids],()⟩

def type (i : ObjectId) : String :=
  match i with
  | 1 => "hour"
  | 3 => "minute"
  | 5 => "dayPeriod"
  | _ => "literal"

def test (key : String) : Value → Value
  | .object id => .primitive (.flag (decide (ascii (type id) = ascii key)))
  | _ => .primitive (.flag false)

def Reads (call : Calls Unit) (h : Heap Unit) :=
  ∀ v ∈ ids, ∃ i, v = .object i ∧
    Get call h i (field "type") v 2 (.normal (spelling (ascii (type i))),h)

theorem reads (call : Calls Unit) {ms a b p} {h : Heap Unit}
    (kept : DenseMap.Grows (parts ms a b p) h) : Reads call h := by
  have one (i : ObjectId) (s : Text) (hit : (parts ms a b p).node i = some (item (type i) s)) :
      Get call h i (field "type") (.object i) 2 (.normal (spelling (ascii (type i))),h) :=
    ⟨some ⟨i,.fresh (spelling (ascii (type i)))⟩,.own (kept.2 i _ hit) rfl,.data⟩
  intro x mem
  rw [ids,List.mem_cons,List.mem_cons,List.mem_cons,List.mem_cons,List.mem_cons] at mem
  rcases mem with hi|hi|hi|hi|hi|bad
  · subst x; exact ⟨1,rfl,one 1 (hourString ms) rfl⟩
  · subst x; exact ⟨2,rfl,one 2 a rfl⟩
  · subst x; exact ⟨3,rfl,one 3 (minuteString ms) rfl⟩
  · subst x; exact ⟨4,rfl,one 4 b rfl⟩
  · subst x; exact ⟨5,rfl,one 5 p rfl⟩
  · cases bad

def Projected (ms : Int) (hour minute : Text) : Prop := ∀ a b p call first second,
  let h := parts ms a b p
  ∃ u v, Reads call h ∧
    Filtered call h u 6 first (test "hour") none ids [.object 1] ∧
    DenseMap.field u h.nodes.length 0 = some (.fresh (.object 1)) ∧
    Get call u 1 (field "value") (.object 1) 2 (.normal (spelling hour),u) ∧
    Reads call u ∧ Filtered call u v 6 second (test "minute") none ids [.object 3] ∧
    DenseMap.field v u.nodes.length 0 = some (.fresh (.object 3)) ∧
    Get call v 3 (field "value") (.object 3) 2 (.normal (spelling minute),v)

theorem projected {ms hour minute} (ok : shows ms hour minute = true) :
    Projected ms hour minute := by
  rw [shows,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  obtain ⟨rfl,rfl⟩ := ok
  intro a b p call first second
  let h := parts ms a b p
  have node : h.node 6 = some (buffer none ids) := rfl
  have size : ids.length ≤ Arrays.maxLength := by decide
  obtain ⟨u,hourRun⟩ := DenseFilter.execute call first (test "hour") node size
  change Filtered call h u 6 first (test "hour") none ids [.object 1] at hourRun
  obtain ⟨v,minuteRun⟩ := DenseFilter.execute call second (test "minute")
    (hourRun.original.2 _ _ node) size
  change Filtered call u v 6 second (test "minute") none ids [.object 3] at minuteRun
  have x := hourRun.original.2 1 (item "hour" (hourString ms)) rfl
  have y := minuteRun.original.2 3 _ (hourRun.original.2 3 (item "minute" (minuteString ms)) rfl)
  exact ⟨u,v,reads call ⟨rfl,fun _ _ keep => keep⟩,hourRun,hourRun.output 0 (.object 1) rfl,
    ⟨some ⟨1,.fresh (spelling (hourString ms))⟩,.own x rfl,.data⟩,reads call hourRun.original,
    minuteRun,minuteRun.output 0 (.object 3) rfl,
    ⟨some ⟨3,.fresh (spelling (minuteString ms))⟩,.own y rfl,.data⟩⟩

end JsProof.Objects.Intl.ZoneClock

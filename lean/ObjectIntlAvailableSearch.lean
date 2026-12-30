import ObjectIntlAvailableArray

/-!
The result is observed twice through Array.prototype.indexOf,
including HasProperty and the actual read at index zero. The proof
uses strict equality on two UTF-16 strings without normalization.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Availability
open Values (Text)
open Locales (text)
open Filter (Memory State)
open ArrayCallback.Dense (base data)
open ArraySearch (prepare requestQuery probe present read Request invoke decideStep equal)
open Canonical (Created normal)

def output (h : Memory) (tag : Text) := (normal 5 h [tag]).2

def lookup (h : Memory) (needle : Text) : ArraySearch.Request :=
  ⟨.indexOf,.object h.nodes.length,text needle,none⟩

variable {h : Memory} {tag : Text}

theorem prepared (made : Canonical.Created 5 h [tag]) (needle : Text) (call : Calls State) :
    prepare (base call) (output h tag) (lookup h needle) =
      some (.normal (requestQuery (base call) (lookup h needle) h.nodes.length 1 none),
        output h tag) := by
  have length : (base call).get (output h tag) h.nodes.length Assign.lengthKey =
      some (.normal (ArrayCallback.indexValue 1),output h tag) := get_iff.mp (made.length call)
  rw [prepare,show ArraySearch.toObject (base call) (output h tag)
      (lookup h needle).receiver = some (.normal h.nodes.length,output h tag) from rfl]
  dsimp only [Option.bind,Outcome.bind]
  rw [length]
  let n := ArraySearch.toLength (ArraySearch.truncate (.ofNat 1))
  change ArraySearch.afterLength _ _ _ n _ = _
  rw [show n = 1 from ArraySearch.length_nat (n:=1) (by decide)]
  rfl

theorem observed (made : Canonical.Created 5 h [tag]) (call : Calls State) :
    probe (base call) .indexOf (output h tag) h.nodes.length 0 =
      some (.normal (some (text tag)),output h tag) := by
  have own := (made.indexed 0 (text tag) (Nat.zero_lt_succ _) rfl).1
  obtain ⟨has,got⟩ := data call made.node own
  unfold output
  rw [present (m:=.indexOf) (by decide) has,ArraySearch.read,got]
  rfl

theorem found (made : Canonical.Created 5 h [tag]) (call : Calls State) :
    ArraySearch.invoke (base call) (output h tag) (lookup h tag) 1 =
      some (.normal (ArrayCallback.indexValue 0),output h tag) := by
  refine ArraySearch.invoke_iff.mpr ⟨⟨.normal (some 0),_,[0]⟩,
    .ready (prepared made tag call) (.stop (Nat.zero_lt_succ _) (observed made call) ?_),
    Nat.le.refl,rfl⟩
  change decideStep .indexOf (text tag) 0 (.normal (some (text tag))) = _
  change (if decide (text tag = text tag) then some _ else none) = _
  rw [decide_eq_true rfl]
  rfl

theorem absent (made : Canonical.Created 5 h [tag]) (call : Calls State) (ne : tag ≠ zxx) :
    ArraySearch.invoke (base call) (output h tag) (lookup h zxx) 1 =
      some (.normal (.primitive (.number (.ofInt (-1)))),output h tag) := by
  have stop : decideStep .indexOf (text zxx) 0 (.normal (some (text tag))) = none := by
    have fresh : text tag ≠ text zxx := by intro eq; cases eq; exact ne rfl
    change (if decide (text tag = text zxx) then some _ else none) = _
    rw [decide_eq_false fresh]
    rfl
  refine ArraySearch.invoke_iff.mpr ⟨⟨.normal none,output h tag,[0]⟩,
    .ready (prepared made zxx call) ?_,Nat.le.refl,rfl⟩
  exact ArraySearch.Visits.more (q:=requestQuery (base call) (lookup h zxx) h.nodes.length 1 none)
    (h:=output h tag) (p:=0) (rest:=⟨.normal none,output h tag,[]⟩)
    (Nat.zero_lt_succ _) (observed made call) stop (.done (Nat.lt_irrefl 1))

end JsProof.Objects.Intl.Availability

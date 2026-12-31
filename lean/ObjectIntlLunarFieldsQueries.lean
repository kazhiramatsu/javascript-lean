import ObjectIntlLunarFieldsPlan
import ObjectIntlLunarFieldsProvider
import ObjectIntlLunarFieldsChecks
import ObjectIntlSubsecondPair

/-!
The en-US numeric date pattern and range separator are locale
assumptions. Include the UTC zone read and perform both endpoint
conversions in order, even when the first date is the later date.
There is no chronological sort and these requests span distinct years.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LunarFields
open Values (Text Number)
open NumberSpan (Item Origin)
open Options (ascii field)
open TemporalEra (decimal)

open TemporalWall (part separator)

def numeric (fs : Fields) (side : Origin) : List Item :=
  [part side "month" (decimal fs.month),part side "literal" (ascii "/"),
   part side "day" (decimal fs.day),part side "literal" (ascii "/"),
   part side "relatedYear" (decimal fs.year)]

def span (left right : Fields) :=
  numeric left .start ++ separator :: numeric right .finish

structure Host where
  one : Calendar → Int → Option (List Item)
  pair : Calendar → Int → Int → Option (List Item)

def model : Host :=
  ⟨fun c ms => (lookup c ms).map (fun fs => numeric fs .shared),
   fun c a b => do
      let x ← lookup c a
      let y ← lookup c b
      guard (x.year ≠ y.year)
      return span x y⟩

def Query.render (q : Query) (c : Calendar) (data : Host) :=
  match q with
  | .single a => data.one c a.year.stamp
  | .range a b => data.pair c a.year.stamp b.year.stamp

def requests (c : Calendar) : Query → Bool
  | .single a => a.year.available c && checks (numeric a.year.data .shared) none a.expect
  | .range a b =>
    a.year.available c && b.year.available c && decide (a.year.data.year ≠ b.year.data.year) &&
    checks (span a.year.data b.year.data) (some .start) a.expect &&
    checks (span a.year.data b.year.data) (some .finish) b.expect

def Compared (xs : List Item) : Query → Prop
  | .single a => Matched xs none a.expect
  | .range a b => Matched xs (some .start) a.expect ∧ Matched xs (some .finish) b.expect

def CallsOn (q : Query) : Prop :=
  ∀ (slots : Slots) owner, slots owner Service.dateTime.name = true →
    ∀ (codec : Strings.Codec) (proto : ObjectId),
      match q with
      | .single a =>
        DateClip.single slots owner (DatePrimitive.ops a.year.stamp codec)
          proto DatePrimitive.heap (.object 0) =
          some (.normal (a.year.stamp,none),DatePrimitive.heap)
      | .range a b =>
        DateClip.pair slots owner (Subsecond.ops a.year.stamp b.year.stamp codec)
          proto Subsecond.heap (.object 0) (.object 4) true =
          some (.normal (a.year.stamp,some b.year.stamp),Subsecond.heap)

def Read (c : Calendar) (a : Input) :=
  a.year.available c = true ∧ Anchor a.year ∧ proven c a.year

def Endpoints (c : Calendar) : Query → Prop
  | .single a => Read c a
  | .range a b => Read c a ∧ Read c b ∧ a.year.data.year ≠ b.year.data.year

def options : Digits.Access.Entries := [("timeZone",.primitive (.text (ascii "UTC")))]

structure Interpreted (c : Calendar) (q : Query) : Prop where
  endpoints : Endpoints c q
  visited : DateAccess.Visited options
  inputs : CallsOn q
  selected : ∃ xs, q.render c model = some xs ∧ Compared xs q

variable {c : Calendar} {q : Query}

theorem read {a : Input} (ok : a.year.available c = true) : Read c a :=
  ⟨ok,anchor _,provider _ _ ok⟩

theorem called (q) : CallsOn q := by
  intro slots owner h codec proto
  cases q with
  | single a => exact DatePrimitive.single h (anchor _).valid codec proto
  | range a b => exact Subsecond.pair (anchor _).valid (anchor _).valid h codec proto true

theorem interpreted (ok : requests c q = true) : Interpreted c q := by
  have inputs := called q
  cases q with
  | single a =>
    rw [requests,Bool.and_eq_true] at ok
    refine ⟨read ok.1, DateAccess.visited _, inputs,_,?_,matched ok.2⟩
    change (lookup c _).map _ = _
    rw [(provider c a.year ok.1).2]
    rfl
  | range a b =>
    rw [requests,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨left,right⟩,different⟩,one⟩,two⟩ := ok
    refine ⟨⟨read left, read right,different⟩, DateAccess.visited _,inputs,
      span a.year.data b.year.data,?_,matched one,matched two⟩
    rw [Query.render,model]
    dsimp only
    rw [(provider c a.year left).2,(provider c b.year right).2]
    change (do guard (a.year.data.year ≠ b.year.data.year)
               return span a.year.data b.year.data : Option (List Item)) = _
    rw [guard,ite_eq_left different]
    rfl

end JsProof.Objects.Intl.LunarFields

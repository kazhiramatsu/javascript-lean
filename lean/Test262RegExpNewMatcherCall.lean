import Test262RegExpNewMatcherDisplay

/-! Require IsRegExp, flags, and the nullish GetMethod outcome
on the original receiver. Conversion of the pattern object happens
later, after the fresh receiver is allocated. Its inherited source
accessor handles every escape choice at the same brand. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpNewMatcher
open Objects
open Values (Text)
open StringScripts (World)
open RegExpIterator (Pattern)
open StringFlags (Realm prototype matchingKey)
open RegExpDisplay.Syntax (Grammar Printed Valid display)
open StringScripts (State)
open RegExpRecompile (displayId)
open RegExpConstructor (sourceKey)

def request (i : ObjectId) (s : Text) : Strings.Protocol.Input :=
  ⟨.matchAll,.primitive (.text s),.object i,.undef⟩

def data (h : World) (i : ObjectId) (k : Key) : Option Objects.Value := do
  match ← search h i k 3 with
  | none => return .undef
  | some ⟨_,.data v ..⟩ => return v
  | _ => none

theorem read_data (scope : StringFlags.Scope) (ok : data h i k = some v) :
    StringFlags.read scope h i k = some (.normal v,h) := by
  obtain ⟨hit,found,last⟩ := Assign.bind_some_iff.mp ok
  apply RegExpFlags.access_iff.mpr
  refine ⟨hit,search_iff.mpr found,?_⟩
  cases hit with
  | none => cases last;exact Read.absent
  | some item =>
    obtain ⟨j,d⟩ := item
    cases d with
    | data => cases last;exact Read.data
    | accessor => cases last

def ports (h : World) (i : ObjectId) := RegExpRecompile.ports ⟨h,fun _ => none⟩ i

theorem global_flags (ok : ports h i = true) (brand : StringFlags.original scope i = some [103]) :
    StringFlags.read scope h i Strings.Protocol.flags =
      some (.normal (.primitive (.text [103])),h) := by
  obtain ⟨main,rest⟩ := Bool.and_eq_true_iff.mp ok
  exact StringFlags.flags brand (search_iff.mpr (of_decide_eq_true main))
    fun f => RegExpRecompile.routed rest (by cases f <;> decide)

def missing (r : Realm) (i : ObjectId) (s : Text) (v : Objects.Value) :=
  decide (StringFlags.original r.scope i = some [103]) &&
  decide (data r.heap i StringScripts.matchKey = some (.object StringFlags.matcher)) &&
  ports r.heap i && decide (data r.heap i matchingKey = some v) &&
  Strings.nullish v && Strings.allowed s

structure Absent (r : Realm) (i : ObjectId) (s : Text) : Prop where
  method : StringEdition.Listed .matchAll
  brand : StringFlags.original r.scope i = some [103]
  isRx : StringFlags.isRegExp r.scope r.heap (.object i) = some (.normal true,r.heap)
  global : StringFlags.read r.scope r.heap i Strings.Protocol.flags =
    some (.normal (.primitive (.text [103])),r.heap)
  fallback : Strings.Protocol.Executed .es2025 (StringFlags.ops r.scope)
    (request i s) r.heap (.normal none,r.heap)
  converted : Strings.Coerced (StringFlags.ops r.scope).strings r.heap (.primitive (.text s))
    .string (StringFlags.ops r.scope).strings.codec.asText (.normal s,r.heap)

theorem absent (ok : missing r i s v = true) : Absent r i s := by
  obtain ⟨left,subject⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨left,nullish⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨left,selected⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨left,ports⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨brand,matchKey⟩ := Bool.and_eq_true_iff.mp left
  have original := of_decide_eq_true brand
  have flags := global_flags ports original
  have inherited := read_data r.scope (of_decide_eq_true matchKey)
  have rx : StringFlags.isRegExp r.scope r.heap (.object i) = some (.normal true,r.heap) := by
    rw [StringFlags.isRegExp,inherited]; rfl
  have got := read_data r.scope (of_decide_eq_true selected)
  refine ⟨StringEdition.listed _,original,rx,flags,?_,
    Strings.coerce_iff.mp (Strings.MatchCreation.primitive subject _ r.heap)⟩
  change Strings.Protocol.Then (StringFlags.isRegExp r.scope r.heap (.object i))
    (Strings.Protocol.Guarded (StringFlags.ops r.scope) (request i s) i) _
  refine .normal rx (.normal flags ?_)
  change Strings.Protocol.Then (Strings.toText (StringFlags.ops r.scope).strings r.heap
    (.primitive (.text [103]))) (Strings.Protocol.Inspected _ _) _
  have text := Strings.MatchCreation.primitive (s := [103]) rfl (StringFlags.ops r.scope).strings r.heap
  exact .normal text (.normal got (.absent nullish))

def original (p : Pattern) : RegExpDisplay.Original := ⟨p.source,[103]⟩

def slots (p : Pattern) (i : ObjectId) : RegExpDisplay.Slots :=
  fun j => if i = j then some (original p) else none

def projected (scope : StringFlags.Scope) (h : World) (i : ObjectId) :=
  decide (StringFlags.original scope i = some [103]) &&
  decide (data h i (.symbol (StringFlags.ops scope).strings.toPrimitive) = some .undef) &&
  decide (data h i Conversion.toStringKey = some (.object displayId)) &&
  RegExpSource.native h i && ports h i

structure Displayed (p : Pattern) (scope : StringFlags.Scope) (h : World) (i : ObjectId) : Prop where
  ordinary : StringFlags.read scope h i (.symbol (StringFlags.ops scope).strings.toPrimitive) =
    some (.normal .undef,h)
  method : StringFlags.read scope h i Conversion.toStringKey = some (.normal (.object displayId),h)
  source : ∀ render, Get
    (RegExpDisplay.calls prototype RegExpSource.fn (slots p i) render StringScripts.getter)
    h i sourceKey (.object i) 3 (.normal (.primitive (.text (render (original p)))),h)
  flags : StringFlags.read scope h i Strings.Protocol.flags =
    some (.normal (.primitive (.text [103])),h)

theorem displayed (p : Pattern) (ok : projected scope h i = true) : Displayed p scope h i := by
  obtain ⟨left,flags⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨left,source⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨left,method⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨brand,plain⟩ := Bool.and_eq_true_iff.mp left
  have slot : slots p i i = some (original p) := ite_eq_left rfl
  exact ⟨read_data scope (of_decide_eq_true plain),read_data scope (of_decide_eq_true method),
    fun _ => RegExpDisplay.inherited slot (RegExpSource.available source) _ _,
    global_flags flags (of_decide_eq_true brand)⟩

end JsProof.Test262.RegExpNewMatcher

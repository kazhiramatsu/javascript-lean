import Test262RegExpNewMatcherCall

/-! RegExpCreate uses RegExpAlloc plus RegExpInitialize. Passing
the object to RegExpInitialize differs from running the constructor's
earlier slot extraction branch. Require the ordinary conversion path
and discharge the sole accepted parse from a printed Pattern. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpNewMatcher
open Objects
open Values (Text)
open StringScripts (World)
open RegExpIterator (Pattern)
open StringFlags (Realm prototype matchingKey)
open RegExpDisplay.Syntax (Grammar Printed Valid display)
open RegExpRecompile (displayId)
open RegExpConstructor (raw ready)
open StringScripts (State getter)
open StringFlags (create)
open RegExpDisplay (Render)

def renderCall (scope : StringFlags.Scope) (i : ObjectId) (s : Text) (h : World)
    (f self : Objects.Value) (args : List Objects.Value) :
    Option (Outcome State Objects.Value) :=
  if f = .object displayId ∧ self = .object i ∧ args = [] ∧ projected scope h i = true
  then some (.normal (.primitive (.text (display s))),h) else none

def ops (scope : StringFlags.Scope) (i : ObjectId) (s : Text) : RegExpConstructor.Ops State :=
  let strings := (StringFlags.ops scope).strings
  let coercion := {strings.conversion with
    callable := fun _ f => decide (f = .object displayId)
    call := renderCall scope i s}
  ⟨{strings with conversion := coercion},StringMatchIterator.ctor,prototype,getter,getter,3,
    fun _ => none,fun source f => decide (source = display s ∧ f = [103])⟩

theorem accepted (scope : StringFlags.Scope) (i : ObjectId) (ok : Printed g s) :
    ∀ x f, (ops scope i s).accepts x f = true →
      Valid g x ∧ Text.Representable x ∧ f = [103] ∧ StringFlags.legal f = true := by
  intro x f same
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true same
  have admissible := RegExpDisplay.Syntax.initialized ok
  exact ⟨admissible.1,admissible.2,rfl,rfl⟩

theorem converted (read : projected scope h i = true) (p : Pattern) (ok : Printed g s) :
    RegExpConstructor.Converted (ops scope i s) h (.object i) (.normal (display s),h) := by
  have path := displayed p read
  have encode : (ops scope i s).strings.codec.asText (.primitive (.text (display s))) =
      some (.normal (display s)) := by
    change (if Strings.allowed (display s) then some (Objects.Completion.normal (display s))
      else none) = _
    rw [ite_eq_left (Strings.allowed_iff.mpr ok.string)]
  have called : renderCall scope i s h (.object displayId) (.object i) [] =
      some (.normal (.primitive (.text (display s))),h) := ite_eq_left ⟨rfl,rfl,rfl,read⟩
  rw [RegExpConstructor.Converted,ite_eq_right (by intro no; cases no)]
  exact .value (.fallback path.ordinary rfl (.immediate
    (.called (out := (.normal (.primitive (.text (display s))),h)) path.method
      (decide_eq_true rfl) called))) encode

def pending (r : Realm) := (r.heap.allocate (raw prototype)).2

def received (r : Realm) (i : ObjectId) :=
  RegExpModifier.proto.check r.heap && projected r.scope (pending r) i

structure Rebuilt (r : Realm) (i : ObjectId) (p : Pattern) (j : ObjectId) (t : Realm) : Prop where
  source : Displayed p r.scope (pending r) i
  different : i ≠ j
  fresh : r.heap.node j = none
  new : t.heap.node j = some StringFlags.literal
  flags : StringFlags.original t.scope j = some [103]
  created : ∀ (g : Grammar) (render : Render), Printed g (render (original p)) →
    let s := render (original p)
    Valid g (display s) ∧
    RegExpConstructor.Constructed (ops r.scope i s) [103] (.object i) r.heap
      (.normal (ready j (display s) [103]),t.heap)

theorem rebuilt (p : Pattern) (ok : received r i = true) (prior : r.heap.node i = some obj) :
    Rebuilt r i p (create r [103]).1 (create r [103]).2 := by
  obtain ⟨proto,path⟩ := Bool.and_eq_true_iff.mp ok
  have fresh := StringFlags.fresh r [103]
  have ne : i ≠ (create r [103]).1 := by
    intro same
    rw [same,fresh.1] at prior
    cases prior
  refine ⟨displayed p path,ne,fresh.1,fresh.2.1,fresh.2.2.1,?_⟩
  intro g render yes
  let s := render (original p)
  let a := ops r.scope i s
  have flags : Strings.toText a.strings (pending r) (.primitive (.text [103])) =
      some (.normal [103],pending r) := Strings.MatchCreation.primitive rfl _ _
  have syntaxOK : a.accepts (display s) [103] = true := decide_eq_true ⟨rfl,rfl⟩
  have valid := accepted r.scope i yes (display s) [103] syntaxOK
  exact ⟨valid.1,.normal (RegExpMatch.Lookup.read proto)
    ⟨rfl,r.heap.allocate_fresh _,r.heap.node_allocate _,
      .normal (converted path p yes)
        (.normal (Strings.coerce_iff.mp flags)
          ⟨syntaxOK,.normal (RegExpConstructor.set_zero r.heap prototype getter 2) rfl⟩)⟩⟩

end JsProof.Test262.RegExpNewMatcher

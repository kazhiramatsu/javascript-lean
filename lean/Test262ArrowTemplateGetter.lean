import Test262ArrowTemplateDisplay

/-!
Read RegExp.prototype.source through its inherited descriptor. Each
literal allocates and initializes a separate matcher. Changing the string
rendering changes neither the allocated objects nor their slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowTemplate
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open Objects.RegExpDisplay (Render Original)
open Objects.RegExpContext (Rule)
open RegExpPatternSource (Source literal compile)
open StringScripts (World)
open RegExpTemplate (Frame)
open Compound.ArithmeticNumber (quotient sum)

def raw (p : Original) : Source := ⟨p.pattern,p.flags⟩

def slots (x : Frame) : Objects.RegExpDisplay.Slots := fun i =>
  if i = x.id then some ⟨x.source,x.flags⟩ else none

def readSource (r : Render) (p : Original) (h : World) : Option (Text × World) := do
  let (x,_,t) ← RegExpPatternSource.enter (raw p) h
  guard (RegExpSource.native t x.id)
  pure (r ⟨x.source,x.flags⟩,t)

structure Query (r : Render) (p : Original) (h : World)
    (x : Frame) (q : Rule) (value : Text) (t : World) : Prop where
  evaluated : RegExpPatternSource.Entered (raw p) h x q t
  original : slots x x.id = some p
  native : RegExpSource.native t x.id = true
  result : value = r p
  getter : Objects.Get
    (Objects.RegExpDisplay.calls StringFlags.prototype RegExpSource.fn (slots x)
      r StringScripts.getter)
    t x.id Objects.RegExpConstructor.sourceKey (.object x.id) 3
    (.normal (.primitive (.text value)),t)

theorem query {r p h value t} (ok : readSource r p h = some (value,t)) :
    ∃ x q, Query r p h x q value t := by
  obtain ⟨⟨x,q,u⟩,created,ok⟩ := unpack ok
  obtain ⟨_,path,ok⟩ := unpack ok
  cases ok
  have entered := RegExpPatternSource.entered created
  have same : (⟨x.source,x.flags⟩ : Original) = p := by
    rw [entered.info.1,entered.info.2.1]
    rfl
  have origin : slots x x.id = some p := by rw [slots,ite_eq_left rfl,same]
  have native := allowed path
  rw [same]
  exact ⟨x,q,entered,origin,native,rfl,
    Objects.RegExpDisplay.inherited origin (RegExpSource.available native) _ _⟩

theorem render_change {r p h v t} (ok : readSource r p h = some (v,t)) (s : Render) :
    v = r p ∧ readSource s p h = some (s p,t) := by
  obtain ⟨⟨x,q,u⟩,created,ok⟩ := unpack ok
  obtain ⟨_,path,ok⟩ := unpack ok
  cases ok
  have entered := RegExpPatternSource.entered created
  have same : (⟨x.source,x.flags⟩ : Original) = p := by
    rw [entered.info.1,entered.info.2.1]
    rfl
  refine ⟨congrArg r same,repack created (repack path ?_)⟩
  change some (s ⟨x.source,x.flags⟩,t) = _
  rw [same]

def initial := RegExpSource.initial.heap
def first := (initial.allocate StringFlags.literal).2
def second := (first.allocate StringFlags.literal).2

theorem first_source (render : Render) :
    readSource render close initial = some (render close,first) := rfl

theorem second_source (render : Render) :
    readSource render arrow first = some (render arrow,second) := rfl

theorem fresh_both (r : Render) :
    ∃ a p b q, Query r close initial a p (r close) first ∧
      Query r arrow first b q (r arrow) second ∧ a.id ≠ b.id := by
  obtain ⟨a,p,h₁⟩ := query (first_source r)
  obtain ⟨b,q,h₂⟩ := query (second_source r)
  refine ⟨a,p,b,q,h₁,h₂,?_⟩
  intro same
  have firstPresent := h₁.evaluated.made.object
  rw [same,h₂.evaluated.made.fresh] at firstPresent
  cases firstPresent

end JsProof.Test262.ArrowTemplate

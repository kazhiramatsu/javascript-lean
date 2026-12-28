import Test262TemplateSteps

/-!
Same-site identity across any chain of registry-preserving operations.
The site is a realm, a compilation and a node within that compilation.
Text and substitutions never classify which site is being executed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateCache
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)


/-- Cooked and raw arrays each have distinct identities, including across sites. -/
structure Apart (i j : ObjectId) : Prop where
  entries : i ≠ j
  left : i ≠ j+1
  right : i+1 ≠ j
  raws : i+1 ≠ j+1

theorem Apart.reverse (a : Apart i j) : Apart j i :=
  ⟨Ne.symm a.entries,Ne.symm a.right,Ne.symm a.left,Ne.symm a.raws⟩

structure Coherent (w : State) : Prop where
  valid : w.Valid
  apart : ∀ {a b x y}, TemplateValues.Template.find a w.cache = some x → TemplateValues.Template.find b w.cache = some y →
    a ≠ b → Apart x.pointer y.pointer

theorem empty (h : Store) : Coherent ⟨h,[]⟩ :=
  ⟨fun _ _ hit => (by cases hit),fun hit => (by cases hit)⟩

/-- Attaching identities to source nodes must be stable through later
requests, fresh ordinary closures and writes to unrelated objects. -/
structure Advance (w u : State) : Prop where
  stays : ∀ {k e}, TemplateValues.Template.find k w.cache = some e → TemplateValues.Template.find k u.cache = some e
  coherent : Coherent w → Coherent u

theorem Advance.refl (w : State) : Advance w w := ⟨fun hit => hit,id⟩

theorem Advance.trans (a : Advance w u) (b : Advance u t) : Advance w t :=
  ⟨fun hit => b.stays (a.stays hit),fun good => b.coherent (a.coherent good)⟩

theorem preserves_live (a : Advance w u) (c : Coherent w)
    (hit : TemplateValues.Template.find k w.cache = some e) : Live u.heap e.proto e.pointer e.parts :=
  ((a.coherent c).valid _ _ (a.stays hit)).2.2

theorem preserved_map {w : State} {h : Store}
    (kept : ∀ {k e}, TemplateValues.Template.find k w.cache = some e →
      Live w.heap e.proto e.pointer e.parts → Live h e.proto e.pointer e.parts) :
    Advance w ⟨h,w.cache⟩ := by
  refine ⟨fun hit => hit,fun ok => ⟨?_,ok.apart⟩⟩
  intro k e found
  obtain ⟨same,bound,present⟩ := ok.valid k e found
  exact ⟨same,bound,kept found present⟩

theorem grows {w : State} {h : Store}
    (kept : ∀ i o, w.heap.node i = some o → h.node i = some o) :
    Advance w ⟨h,w.cache⟩ :=
  preserved_map fun _ live => ⟨kept _ _ live.template,kept _ _ live.spelling⟩

theorem distinct_old {w : State} (step : Request w k p xs i u) (ok : Coherent w)
    (other : j ≠ k) (seen : TemplateValues.Template.find j u.cache = some entry) : Apart i entry.pointer := by
  have prior : TemplateValues.Template.find j w.cache = some entry := (step.others other).symm.trans seen
  cases was : TemplateValues.Template.find k w.cache with
  | some old =>
    have current : TemplateValues.Template.find k w.cache = some ⟨k,p,xs,i⟩ := by
      cases step with
      | hit _ _ hit => exact hit
      | fresh _ _ miss => rw [miss] at was; cases was
    exact ok.apart current prior (Ne.symm other)
  | none =>
    obtain ⟨f,g⟩ := step.fresh_id was
    have live := (ok.valid _ _ prior).2.2
    have x := live.template
    have y := live.spelling
    exact ⟨fun eq => (by rw [eq,x] at f; cases f),
      fun eq => (by rw [eq,y] at f; cases f),
      fun eq => (by rw [eq,x] at g; cases g),
      fun eq => (by rw [eq,y] at g; cases g)⟩

theorem advance (step : Request w k p xs i u) : Advance w u := by
  constructor
  · intro j e seen
    by_cases eq : j = k
    · subst j
      cases step with
      | hit => exact seen
      | fresh _ _ miss => rw [miss] at seen; cases seen
    · exact (step.others eq).trans seen
  · intro ok
    refine ⟨step.valid ok.valid,?_⟩
    intro a b x y first second ne
    by_cases ak : a = k
    · subst a
      cases Option.some.inj (step.recorded.symm.trans first)
      exact distinct_old step ok (Ne.symm ne) second
    by_cases bk : b = k
    · subst b
      cases Option.some.inj (step.recorded.symm.trans second)
      exact (distinct_old step ok ak first).reverse
    exact ok.apart ((step.others ak).symm.trans first) ((step.others bk).symm.trans second) ne

theorem identity (init : Coherent w)
    (one : Request w a pa xs i t) (between : Advance t u) (two : Request u b pb ys j v) :
    (i = j ↔ a = b) ∧ (i+1 = j+1 ↔ a = b) ∧
      (a ≠ b → Apart i j) ∧
      Live v.heap pa i xs ∧ Live v.heap pb j ys := by
  have endState := (advance one).trans (between.trans (advance two))
  have last := endState.coherent init
  have first := (advance two).stays (between.stays one.recorded)
  have diff : a ≠ b → Apart i j := last.apart first two.recorded
  have eq : i = j ↔ a = b := by
    constructor
    · intro same
      by_cases alias : a = b
      · exact alias
      · exact False.elim ((diff alias).entries same)
    · intro same
      subst b
      exact congrArg Entry.pointer (Option.some.inj (first.symm.trans two.recorded))
  exact ⟨eq,⟨fun raw => eq.mp (Nat.succ.inj raw),fun same => congrArg Nat.succ (eq.mpr same)⟩,
    diff,(last.valid _ _ first).2.2,(last.valid _ _ two.recorded).2.2⟩

end JsProof.Test262.TemplateCache

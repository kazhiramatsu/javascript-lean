import Test262TypedSliceDetachResult

/-!
One request from each fresh callback execution, including ordinary edits
and the actual constructor path. In the two-call form the holder and
counter cross the slice boundary. The alternate constructor selection is
preserved separately from the expected constructor on the second result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness Capacity)
open TypedArrays.Window (Span Transfer)
open TypedArrays.Species (Arguments Sufficient Produced)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (Request Built Detached)
open TypedSpecies (Memory sourceBuffer outputBuffer resultId initial customId)
open SpeciesConstructor (Selected)

structure Executed (a : Task) (e : Element) (f : Factory) : Prop where
  source : Built a.run.source e f
  dest : Built a.target (a.hook.kind e) f
  found : TypedSpecies.Inherited (a.run.source.layout e f) .slice
  setup : Installed a (realm a)
  prepare : TypedArrays.Window.Prepared (TypedWindow.ops .absent) (sample a e f) a.run.request
    TypedWindow.initial (.normal a.run.span,TypedWindow.initial)
  selectedCtor : Selected selection (entry a) 0 (.normal a.hook.constructor,selected a)
  construct : (ops a e f).construct a.hook.constructor (args a) (selected a) =
    some (.normal (.object resultId),finalHeap a e)
  detached : Detached ((if a.hook = .result then a.target else a.run.source).layout
      (if a.hook = .result then a.hook.kind e else e) f)
      (if a.hook = .result then a.target.capacity (a.hook.kind e)
       else a.run.source.capacity e)
  effect : (finalHeap a e).extra = ⟨a.run.before+1,some a.hook.owner,events a e⟩

variable {a : Task} {e : Element} {f : Factory} {flags : Features} {p : Program}

theorem executed (a : Task) (e : Element)
    (member : f ∈ TypedArraySetup.factories .mutable flags) : Executed a e f :=
  ⟨(ready a e member).1,(ready a e member).2,TypedSpecies.lookup _ _,initialized a,
    arguments a e f,choice a,called a e f,invalidated a e f,ran a e⟩

structure Raised (a : Task) (e : Element) (f : Factory) (count : Nat) : Prop where
  ran : Executed a e f
  caller : (entry a).extra.counter = 0+1
  countOK : (finalHeap a e).extra.counter = count
  error : Responds a e f .typeError
  destination : a.hook = .result → Stage a e f .typeError ∧ validation a e f = .typeError
  source : a.hook ≠ .result → Stage a e f (.normal (result a e f)) ∧
    validation a e f = .normal (result a e f) ∧ ¬ Stage a e f .typeError

structure Pair (first second : Task) (e : Element) (f : Factory)
    (before after : Nat) (again : Bool) : Prop where
  prior : Executed first e f
  seen : Observed first e f
  number : (finalHeap first e).extra.counter = before
  counter : (entry second).extra.counter = (finalHeap first e).extra.counter
  shared : (entry second).node 3 = (finalHeap first e).node 3
  later : Executed second e f
  resultOK : Observed second e f
  original : again = true → (result second e f).view.element = e
  numberOK : (finalHeap second e).extra.counter = after

def ScenarioOK (p : Program) (e : Element) (f : Factory) : Prop :=
  match p.pair with
  | none => Raised ⟨.positive,p.hook⟩ e f p.finalCount
  | some (n,extra) =>
    Pair ⟨.empty,p.hook⟩ ⟨.cancel,p.hook⟩ e f n p.finalCount extra

def legal (p : Program) (e : Element) : Bool :=
  decide (TypedArrays.Species.big (p.hook.kind e) = TypedArrays.Species.big e) &&
  decide (p.finalCount = 2) &&
  match p.pair with
  | none => true
  | some (n,extra) => decide (p.hook ≠ .getter ∧ p.hook ≠ .result ∧
      n = 1 ∧ (extra = true → p.hook.kind e = e))

theorem case_ok (valid : legal p e = true) (member : f ∈ TypedArraySetup.factories .mutable flags) :
    ScenarioOK p e f := by
  rw [legal,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at valid
  obtain ⟨⟨same,done⟩,rest⟩ := valid
  rw [ScenarioOK,done]
  cases mode : p.pair with
  | none =>
    let a : Task := ⟨.positive,p.hook⟩
    have run := executed a e member
    show Raised a e f 2
    refine ⟨run,rfl,?_,?_,?_,?_⟩
    · rw [run.effect];rfl
    · by_cases result : a.hook = .result
      · exact (bad_result result e f).2.2
      exact (bad_source result same f (show 0 < 1 by decide)).2.2
    · intro bad; exact ⟨failed bad e f,invalid bad e f⟩
    · intro live
      have ready := created live (e:=e) same f
      exact ⟨ready,TypedSliceDetach.valid live e f,distinct_failures ready⟩
  | some r =>
    obtain ⟨n,extra⟩ := r
    rw [mode] at rest
    have props : p.hook ≠ .getter ∧ p.hook ≠ .result ∧ n = 1 ∧
        (extra = true → p.hook.kind e = e) := of_decide_eq_true rest
    obtain ⟨_,live,rfl,again⟩ := props
    let x : Task := ⟨.empty,p.hook⟩
    let y : Task := ⟨.cancel,p.hook⟩
    show Pair x y e f 1 2 extra
    have fill := executed x e member
    have next := executed y e member
    refine ⟨fill,skipped (a:=x) live same f rfl,?_,?_,?_,next,
      skipped (a:=y) live same f rfl,again,?_⟩
    · rw [fill.effect];rfl
    · rw [fill.effect];rfl
    · unfold x y
      cases k : p.hook <;> rfl
    · rw [next.effect];rfl
end JsProof.Test262.TypedSliceDetach

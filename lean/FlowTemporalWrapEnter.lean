import FlowTemporalWrapPlain

/-!
Bindings outside the current declaration list are preserved in
the reconstructed state. This gives a fresh largestUnit cell even in
a later block after the heap has grown.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrapComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalWrap (Block Assertion)
variable {xs ys : List Assertion} {q : Block} {qs rs : List Block}

open TemporalMove (Statement names)
open TemporalDay (found Extension)
open TemporalWrap (Outer initial header unitKey)
open TemporalMoveComposition (constants_iff)
variable {ds : List Statement} {st last : Store}

theorem scope_exact (strict : Bool) (ok : ds.all TemporalMatrix.allowed)
    (ready : TemporalMove.State r.prior c st e w a)
    (unique : TemporalDay.unique (names ds)) (vacant : TemporalDay.vacant e (names ds))
    (localOnly : st.slot ≠ .variableCell) (noVars : TemporalMove.hoist ds = false)
    (trace : TemporalMove.run c st ds = some last) :
    ∃ f t b, scopeImage strict r c st e w a ds = some (f,t,b) ∧
      Pass (declare strict r c e ds f) w a t b ∧ Extension w a t b ∧
      TemporalMove.State r.prior c last f t b ∧
      ∀ k, k ∉ names ds → found f k = found e k := by
  obtain ⟨g,decl,wait,keep,_⟩ := TemporalDay.declare (.script strict) unique vacant
  have sc : TemporalMove.Scope st g ds := by
    refine ⟨wait,?_⟩
    rintro (bad|bad)
    · exact False.elim (localOnly bad)
    · rw [noVars] at bad; contradiction
  have enter := constants_iff.mpr decl
  have state : TemporalMove.State r.prior c st g w a := ready.locals rfl (fun h => keep _ _ h)
  obtain ⟨f,t,b,result,run,ex,last⟩ := concrete_exact strict ok state sc trace
  refine ⟨f,t,b,Assign.bind_some_iff.mpr
    ⟨g,TemporalDistanceComposition.bindings_iff.mp enter,result⟩,
    choose_iff.mpr ⟨g,before_iff.mpr ⟨enter,run⟩⟩,ex,last,?_⟩
  intro k outside
  have seen := (TemporalMatrixComposition.setup_iff ok).mp run
  exact (TemporalWrap.retained seen ok outside).trans (TemporalBoundary.declareOther decl outside)

theorem prelude_exact (strict opt : Bool) (ready : TemporalMatrix.Ready r c.p w)
    (target : Object) (a : Calendars) :
    ∃ f t b, scopeImage strict r c {} ⟨target,[]⟩ w a (header opt) = some (f,t,b) ∧
      Pass (prelude strict opt r c target f) w a t b ∧ Extension w a t b ∧
      TemporalMove.State r.prior c (initial opt) f t b ∧ Outer f := by
  have state : TemporalMove.State r.prior c {} ⟨target,[]⟩ w a :=
    ⟨ready.live.before,by intro _ _ h; cases h⟩
  obtain ⟨f,t,b,result,run,ex,last,held⟩ := scope_exact strict (ds:=header opt)
    (by cases opt <;> rfl) state (by cases opt <;> decide) (fun _ _ => rfl)
    (by intro h; cases h) (by cases opt <;> rfl) (TemporalWrap.start c opt)
  refine ⟨f,t,b,result,run,ex,last,?_⟩
  intro k kn ko
  have absent : k ∉ names (header opt) := by
    cases opt <;> simp only [header,Bool.false_eq_true,↓reduceIte,names,List.mem_cons,
      List.not_mem_nil,kn,ko,or_self,not_false_eq_true]
  exact held _ absent

theorem enter_exact (strict : Bool) (ready : TemporalMove.State r.prior c (initial opt) e w a)
    (root : Outer e) (ok : TemporalWrap.okNames q)
    (trace : TemporalMove.run c (initial opt) q.locals = some last) :
    ∃ f t b, scopeImage strict r c (initial opt) e w a q.locals = some (f,t,b) ∧
      Pass (declare strict r c e q.locals f) w a t b ∧ Extension w a t b ∧
      TemporalMove.State r.prior c last f t b ∧ found f unitKey = none := by
  obtain ⟨fresh,apart⟩ := TemporalWrap.blockNames ok
  have empty : TemporalDay.vacant e (names q.locals) := by
    intro k hk
    obtain ⟨cn,co,_⟩ := apart k hk
    exact root k cn co
  obtain ⟨f,t,b,result,run,ex,last,held⟩ := scope_exact strict (TemporalWrap.locals q.dates)
    ready fresh empty (by intro h; cases opt <;> cases h) (TemporalWrap.localNoHoist _) trace
  have absent : unitKey ∉ names q.locals := fun h => (apart _ h).2.2 rfl
  exact ⟨f,t,b,result,run,ex,last,(held _ absent).trans (root unitKey (by decide) (by decide))⟩

end JsProof.Test262.TemporalWrapComposition

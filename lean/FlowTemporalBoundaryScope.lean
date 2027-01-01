import FlowTemporalBoundaryLiteral

/-!
The legacy scope projection separates lexical checks from object
allocation. Reserve all names before entering the heap computation.
Only its successful completion permits checking the corresponding
initializers and the subsequent global declarations against the target.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundaryComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At)
open TemporalDay (Extension)
open Civil.Shift (Amount)
open TemporalBoundary (Host Entry Source Start variables cursor)
open TopLevel (Env)
open TemporalDense
variable {S α : Type} {w t u m : World S} {a b l : Calendars}
  {i j h id : ObjectId} {k : Nat} {v z out : DateValue} {d : Amount} {src : Source}
  {r : Host} {strict sub back : Bool} {p : Params} {pr : TemporalBoundary.Program}
  {e f g : Env} {ds : List (Entry Amount)} {xs : List (Entry Start)}

open TemporalBoundary (Bindings Scope variables)
open TemporalMoveComposition (constants_iff globals_iff)
variable {bs : Bindings} {c : Plan S}

def globals (strict : Bool) (f g : Env) : Prop :=
  TemporalPlans.Trace (TemporalMoveComposition.declarations strict .variable variables) f () g ∧
    g.locals = f.locals ∧ TemporalChain.Vars variables g

def scopedPlan (strict : Bool) (xs : Bindings) (g : Env) (code : Plan S) : Plan S :=
  choose fun e =>
    before (fun _ _ => TemporalPlans.Trace
      (TemporalMoveComposition.declarations strict .constant (xs.map Prod.fst)) ⟨{},[]⟩ () e) <|
    after code fun _ _ => ∃ f, InitializeAll strict e xs f ∧ f.target = {} ∧
      (∀ k v, (k,v) ∈ xs → Flow.Counter.Trace (Flow.Counter.see strict k v) f () f ∧
        ∀ x, f.assign (.script strict) k x = none) ∧ globals strict f g

theorem scopedPlan_iff : Pass (scopedPlan strict bs g c) w a t b ↔
    Pass c w a t b ∧ Scope strict bs g := by
  rw [scopedPlan,choose_iff]
  constructor
  · rintro ⟨e,pre⟩
    obtain ⟨decl,post⟩ := before_iff.mp pre
    obtain ⟨ran,f,init,tgt,tests,vars,localEq,valid⟩ := after_iff.mp post
    exact ⟨ran,⟨f,vars_iff.mp ⟨⟨e,decl,init⟩,tgt,tests⟩,globals_iff.mp vars,localEq⟩,valid⟩
  · rintro ⟨ran,⟨⟨f,block,vars,localEq⟩,valid⟩⟩
    obtain ⟨⟨e,decl,init⟩,tgt,tests⟩ := vars_iff.mpr block
    exact ⟨e,before_iff.mpr ⟨decl,after_iff.mpr
      ⟨ran,f,init,tgt,tests,globals_iff.mpr vars,localEq,valid⟩⟩⟩

end JsProof.Test262.TemporalBoundaryComposition

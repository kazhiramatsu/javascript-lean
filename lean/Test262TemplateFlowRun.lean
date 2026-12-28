import Test262TemplateTags
import Test262TemplateCacheLoop
import Test262FunctionNewConstruct

/-!
Repeated tagged calls with effectful callbacks. The executable traversal and its derivation agree in both directions. Source identity is the parse node, independently of substitution values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateFlow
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
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (closure allocated)
open TemplateCache (assign global Apart)
open ArrowBindings (property property_observed)

open FunctionReturn (fetch initializeNames)
open Objects.Assign (indexKey lengthKey)
open TemplateTags (assign_read)

structure Frame where
  world : State
  vars : Object
  cursor : Nat
  callee : ObjectId

structure Source (I : Type) where
  node : Site
  pieces : Parts
  action : I
  deriving Lean.ToExpr

abbrev Body (I : Type) := I → Frame → State → ObjectId → Option Frame
abbrev Rule (I : Type) := I → Frame → State → ObjectId → Frame → Prop

variable {I : Type}

/-- Between two requests, a tag may mutate globals and unsealed
arrays but must preserve the recorded template objects. -/
structure Interpreter (I : Type) where
  eval : Body I
  rule : Rule I
  exactStep : ∀ op f u i t, eval op f u i = some t ↔ rule op f u i t
  advances : ∀ {op f u i t}, rule op f u i t → Advance u t.world

def run (m : Interpreter I) : List (Source I) → Frame → Option (List ObjectId × Frame)
  | [],f => some ([],f)
  | x::xs,f => do
    let (i,u) ← request f.world x.node base x.pieces
    let t ← m.eval x.action f u i
    let (is,z) ← run m xs t
    pure (i::is,z)

structure Issued (m : Interpreter I) (x : Source I) (f : Frame)
    (i : ObjectId) (u : State) (t : Frame) : Prop where
  site : Request f.world x.node base x.pieces i u
  effects : m.rule x.action f u i t

inductive Trace (m : Interpreter I) : List (Source I) → Frame → List ObjectId → Frame → Prop where
  | nil : Trace m [] f [] f
  | cons : Issued m x f i u t → Trace m xs t ids z → Trace m (x :: xs) f (i :: ids) z

variable {m : Interpreter I} {x y : Source I} {xs : List (Source I)}

theorem Issued.advance (step : Issued m x f i u t) : Advance f.world t.world :=
  (TemplateCache.advance step.site).trans (m.advances step.effects)

theorem Trace.advance (path : Trace m xs f ids z) : Advance f.world z.world := by
  induction path with
  | nil => exact Advance.refl _
  | cons step _ ih => exact step.advance.trans ih

theorem Trace.size (path : Trace m xs f ids z) : ids.length = xs.length := by
  induction path with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem run_iff (good : Coherent f.world) :
    run m xs f = some (ids,z) ↔ Trace m xs f ids z := by
  constructor
  · intro ok
    induction xs generalizing f ids with
    | nil => cases ok; exact .nil
    | cons x xs ih =>
      obtain ⟨⟨i,u⟩,seen,ok⟩ := unpack ok
      obtain ⟨t,body,ok⟩ := unpack ok
      obtain ⟨⟨js,t'⟩,tail,ok⟩ := unpack ok
      cases ok
      have step : Issued m x f i u t :=
        ⟨(request_iff good.valid).mp seen,(m.exactStep ..).mp body⟩
      exact .cons step (ih (step.advance.coherent good) tail)
  · intro path
    induction path with
    | nil => rfl
    | cons step _ ih =>
      exact repack ((request_iff good.valid).mpr step.site) (repack
        ((m.exactStep ..).mpr step.effects) (repack (ih (step.advance.coherent good)) rfl))

theorem Trace.sameResult (good : Coherent f.world) (a : Trace m xs f ids z)
    (b : Trace m xs f ids' z') : (ids,z) = (ids',z') :=
  Option.some.inj (((run_iff good).mpr a).symm.trans ((run_iff good).mpr b))

/-- Compare any two calls separated by an arbitrary successful run.
The caller may update variables, push into a captured array, allocate
closures or create further templates in the intervening steps. -/
theorem compare (good : Coherent f.world)
    (one : Issued m x f i u t) (middle : Trace m xs t ids g)
    (two : Issued m y g j v z) :
    (i = j ↔ x.node = y.node) ∧ (i+1 = j+1 ↔ x.node = y.node) ∧
    (x.node ≠ y.node → Apart i j) ∧
    Live v.heap base i x.pieces ∧ Live v.heap base j y.pieces :=
  identity good one.site ((m.advances one.effects).trans middle.advance) two.site

end JsProof.Test262.TemplateFlow

import Test262TemplateExpressionsFlow

/-!
Resolve closed string and number substitutions on the shared StringScripts heap.
A property reference uses ordinary Get with the original object as receiver.
Each function body here is closed. It either returns a literal or throws a
new Test262Error. The reader disallows reads of unmodeled function slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateExpressions
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open StringScripts (World State Member Body invoke call user operations lookup lookup_iff)
open AnnexProperty (allowed permit)

inductive Declaration where
  | fn (body : Body)
  | object (name : String) (members : List (Key × Member))
  deriving Lean.ToExpr, Repr

def remember (name : String) (v : V) (t : World) : Option World := do
  guard (t.extra.binding name).isNone
  pure {t with extra.locals := ⟨name,v,false⟩::t.extra.locals}

def declare (h : World) : Declaration → Option World
  | .fn b => do
    let (.data v _ _ _,t) ← StringScripts.field (.method b) h | none
    remember "fn" v t
  | .object name ms => do
    let (v,t) ← StringScripts.evaluate (.object ms) h
    remember name v t

def setup (h : World) : List Declaration → Option World
  | [] => some h
  | d::ds => do setup (← declare h d) ds

inductive Declared : List Declaration → World → World → Prop where
  | nil : Declared [] h h
  | cons : declare h d = some t → Declared ds t u → Declared (d::ds) h u

theorem setup_iff : setup h ds = some t ↔ Declared ds h t := by
  constructor
  · intro ok
    induction ds generalizing h with
    | nil => cases ok; exact .nil
    | cons d ds ih =>
      obtain ⟨_,first,rest⟩ := unpack ok
      exact .cons first (ih rest)
  · intro done
    induction done with
    | nil => rfl
    | cons first _ ih => rw [setup,first]; exact ih

inductive Atom where
  | primitive (value : Datum)
  | name (name : String)
  | field (name : String) (key : Key) (called : Bool)
  | fn
  | iife (body : Body)
  deriving Lean.ToExpr, Repr

def method (h : World) (name : String) (k : Key) (called : Bool) : Option (Outcome State V) := do
  let .object i ← h.extra.read name | none
  let pair ← StringScripts.lookup h i k
  if called then pair.bind fun fn u => call u fn (.object i) []
  else pure pair

theorem read_field {h : World} :
    method h name k false = some out ↔
      ∃ i, h.extra.read name = some (.object i) ∧
        Get StringScripts.getter h i k (.object i) 3 out := by
  constructor
  · intro ok
    obtain ⟨v,read,ok⟩ := unpack ok
    cases v with
    | object i =>
      obtain ⟨_,look,ok⟩ := unpack ok
      cases ok
      exact ⟨i,read,lookup_iff.mp look⟩
    | _ => cases ok
  · rintro ⟨i,read,look⟩
    rw [method,read]
    dsimp only [Bind.bind,Option.bind]
    rw [lookup_iff.mpr look]; rfl

theorem call_field {h : World} (read : h.extra.read name = some (.object i))
    (get : Get StringScripts.getter h i k (.object i) 3 (.normal f,t)) :
    method h name k true = call t f (.object i) [] := by
  rw [method,read]
  dsimp only [Bind.bind,Option.bind]
  rw [lookup_iff.mpr get]; rfl

/-- The selected zero-argument closures do not use this or arguments. -/
def atom : Flow.Eval Atom State
  | .primitive v,h => some (.normal (.primitive v),h)
  | .name name,h => do pure (.normal (← h.extra.read name),h)
  | .field name k called,h => method h name k called
  | .fn,h => do
    let .object i ← h.extra.read "fn" | none
    invoke (← user h i) h
  | .iife b,h => do
    let (.data (.object i) _ _ _,t) ← StringScripts.field (.method b) h | none
    invoke (← user t i) t

abbrev AtomRun : Flow.Rules Atom State := fun a h out => atom a h = some out

inductive Expr where
  | atomic (a : Atom)
  | nested (l : Literal Atom)
  deriving Lean.ToExpr, Repr

def textValue (s : Text) := Objects.Value.primitive (.text s)

def evaluate : Flow.Eval Expr State
  | .atomic a,h => atom a h
  | .nested l,h => (Flow.evaluate operations atom l h).map (Outcome.map textValue)

def Evaluated : Flow.Rules Expr State
  | .atomic a,h,out => AtomRun a h out
  | .nested l,h,out =>
    ∃ mid, Flow.Evaluates operations AtomRun l h mid ∧ Outcome.map textValue mid = out

theorem evaluated (x h out) : evaluate x h = some out ↔ Evaluated x h out := by
  cases x with
  | atomic => exact Iff.rfl
  | nested l =>
    constructor
    · intro ok
      obtain ⟨u,hit,eq⟩ := Assign.map_some ok
      exact ⟨u,(Flow.evaluate_iff (fun _ _ _ => Iff.rfl)).mp hit,eq⟩
    · rintro ⟨u,hit,rfl⟩
      have step : Flow.evaluate operations atom l h = some u :=
        (Flow.evaluate_iff (fun _ _ _ => Iff.rfl)).mpr hit
      rw [evaluate,step]; rfl

abbrev render := Flow.evaluate operations evaluate
abbrev Rendered := Flow.Evaluates operations Evaluated

theorem render_iff : render l h = some out ↔ Rendered l h out :=
  Flow.evaluate_iff evaluated

end JsProof.Test262.TemplateExpressions

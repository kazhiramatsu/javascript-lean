import FlowBinaryEffect

/-!
Both operands have already produced values when these plans start.
Convert from left to right even for the reversed relational tests. The
primitive operation runs only when both conversions complete normally.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryComposition
open Values Objects BinaryScript
open GeneratorMeta (V key str flag num)
open Objects.Compound (Binary)
open Flow.Effect (Implements)

variable {sys : Runtime} {h t u : World} {strict : Bool} {r : Reply}
  {v x y : V} {fault : Fault} {e left right : BinaryScript.Expr}
variable {op : Binary} {cmp : Relational.Op} {out : Objects.Completion Bool}

def convert (op : Binary) (x : V) : Term :=
  fromObject <| Flow.ObjectEffect.lift fun h => Compound.convert arithmetic op h x

theorem convert_matches (op : Binary) (x : V) :
    Implements sys (convert op x) (fun h => converted op h x) :=
  object_matches <| Flow.ObjectEffect.atomic fun h => Compound.convert arithmetic op h x

def calculatePlan (op : Binary) (x y : V) : Term :=
  next (convert op x) fun a => next (convert op y) fun b =>
    atom fun h => primitive op h a b

theorem calculate_matches (op : Binary) (x y : V) :
    Implements sys (calculatePlan op x y) (fun h => calculate op h x y) :=
  next_matches (convert_matches op x) fun a => next_matches (convert_matches op y) fun b =>
    atom_matches fun h => primitive op h a b

theorem calculate_plan_iff :
    Flow.Runs sys (calculatePlan op x y) h r t ↔ Calculated op h x y (r,t) :=
  (calculate_matches op x y).trans calculate_iff

theorem conversions (ran : Flow.Runs sys (calculatePlan op x y) h (.ok v) t) :
    ∃ a u b w, Compound.Converted arithmetic op h x (.normal a,u) ∧
      Compound.Converted arithmetic op u y (.normal b,w) ∧ primitive op w a b = some (.ok v,t) :=
  calculation_order ((calculate_matches op x y).mp ran)

theorem left_failed (bad : Flow.Runs sys (convert op x) h (.error fault) t) :
    Flow.Runs sys (calculatePlan op x y) h (.error fault) t :=
  next_iff.mpr (.inl ⟨_,bad,rfl⟩)

def toPrimitive (hint : Option Conversion.Hint) (x : V) : ObjectStep V :=
  Flow.ObjectEffect.lift fun h => coerce h hint x

theorem coercion (hint : Option Conversion.Hint) (x : V) :
    Implements sys (toPrimitive hint x) (fun h => coerce h hint x) :=
  Flow.ObjectEffect.atomic _

theorem coercion_iff {hint : Option Conversion.Hint} {c : Objects.Completion V} :
    Flow.Runs sys (toPrimitive hint x) h c t ↔ Coerced h hint x (c,t) :=
  (coercion hint x).trans coerce_iff

def comparison (cmp : Relational.Op) (x y : V) : ObjectStep Bool :=
  Flow.ObjectEffect.next (toPrimitive (some .number) x) fun a =>
  Flow.ObjectEffect.next (toPrimitive (some .number) y) fun b =>
    Flow.ObjectEffect.lift fun h => Relational.finish primitiveLess cmp h a b

theorem compare_matches (cmp : Relational.Op) (x y : V) :
    Implements sys (comparison cmp x y)
      (fun h => Relational.run conversion arithmetic.symbol primitiveLess cmp h x y) :=
  Flow.ObjectEffect.chain (coercion (some .number) x) fun a =>
  Flow.ObjectEffect.chain (coercion (some .number) y) fun b =>
    Flow.ObjectEffect.atomic fun h => Relational.finish primitiveLess cmp h a b

theorem comparison_iff :
    Flow.Runs sys (comparison cmp x y) h out t ↔
      Relational.Evaluates conversion arithmetic.symbol primitiveLess cmp h x y (out,t) :=
  (compare_matches cmp x y).trans Relational.run_iff

def asFlag (p : ObjectStep Bool) : ObjectStep V :=
  p.bind fun result => .read fun h =>
    let pair := Objects.Outcome.map flag (result,h)
    .write pair.2 (.done pair.1)

theorem order_matches (cmp : Relational.Op) (x y : V) :
    Implements sys (fromObject (asFlag (comparison cmp x y)))
      (fun h => applyValues (.order cmp) x y h) :=
  object_matches (Flow.ObjectEffect.map (compare_matches cmp x y) (Objects.Outcome.map flag))

end JsProof.Test262.BinaryComposition

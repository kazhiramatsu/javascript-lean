import Test262BinaryLiteral

/-!
Expression evaluation. Resolve a reference before running the RHS.
Ordinary binary operands run before either primitive conversion, and
logical operators select a value without coercing the selected result.
The closed direct-eval fragment has neither declarations nor directives.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open Values Objects
open GeneratorMeta (V key str flag num unpack repack guarded)
open Objects.Compound (Binary)

def applyValues (op : Operator) (x y : V) (h : World) : Step :=
  match op with
  | .numeric b => calculate b h x y
  | .order ord =>
    let out := Relational.run conversion arithmetic.symbol primitiveLess ord h x y
    lift (out.map (Objects.Outcome.map flag))
  | .equal false inv => lift (loose h inv x y)
  | .equal true inv => done h (flag (ObjectBox.strict x y != inv))
  | .sequence => done h y
  | .set | .and | .or => none

def store (strict bound : Bool) (name : String) (v : V) (h : World) : Step :=
  if strict && !bound then fail h .referenceError
  else done (put h name v) v

def binary (strict : Bool) (runLeft runRight : World → Step)
    (h : World) (op : Operator) (left : Expr) : Step :=
  match op with
  | .set =>
    match left with
    | .property x field =>
      forward (reference h x) (assignField strict field runRight)
    | .name x => forward (runRight h) (store strict (lookup h x).isSome x)
    | _ => none
  | .and => forward (runLeft h) fun a t => if ObjectBox.truth a then runRight t else done t a
  | .or => forward (runLeft h) fun a t => if ObjectBox.truth a then done t a else runRight t
  | .numeric _ | .order _ | .equal .. | .sequence =>
    forward (runLeft h) fun a t =>
      forward (runRight t) fun b u => applyValues op a b u

def Expr.identifier : Expr → Option String
  | .name x => some x
  | .group expr => expr.identifier
  | _ => none

def stringify (receiver : V) (h : World) : Step := do
  let .object i := receiver | none
  let method ← readData h i Conversion.toStringKey
  let .object fn := method | fail h .typeError
  if callable h fn then lift (execute h fn receiver []) else fail h .typeError

theorem stringify_receiver (found : readData h i Conversion.toStringKey = some (.object fn))
    (ok : callable h fn = true) :
    stringify (.object i) h = lift (execute h fn (.object i) []) := by
  dsimp only [stringify]
  rw [found]
  dsimp only [Option.bind,Bind.bind]
  rw [ok]
  rfl

def evaluate (strict : Bool) : Expr → World → Step
  | .literal v,h => done h v
  | .stringify expr,h => forward (evaluate strict expr h) stringify
  | .name x,h => reference h x
  | .property x field,h => forward (reference h x) (getField field)
  | .object fields,h => literal h fields
  | .immediate trace k c,h => immediateObject h trace k c
  | .immediateThrow trace value,h => immediateThrow h trace value
  | .closure c,h => createFunction h c
  | .call name,h => forward (reference h name) (callFree strict)
  | .group expr,h | .direct expr,h => evaluate strict expr h
  | .unary .typeOf arg,h =>
    match arg.identifier with
    | some x => done h (typeOf h ((lookup h x).getD .undef))
    | none => forward (evaluate strict arg h) (unary .typeOf)
  | .unary op arg,h => forward (evaluate strict arg h) (unary op)
  | .binary op left right,h =>
    binary strict (evaluate strict left) (evaluate strict right) h op left
  | .invoke ctor method none,h => invoke ctor method none h
  | .invoke ctor method (some arg),h =>
    forward (evaluate strict arg h) fun a t => invoke ctor method (some a) t

theorem short_and (first : evaluate s x h = some (.ok v,t)) (neg : ObjectBox.truth v = false) :
    evaluate s (.binary .and x y) h = done t v := by
  rw [evaluate,binary,first]
  change (if ObjectBox.truth v then _ else _) = _
  rw [neg]
  rfl

theorem short_or (first : evaluate s x h = some (.ok v,t)) (pos : ObjectBox.truth v = true) :
    evaluate s (.binary .or x y) h = done t v := by
  rw [evaluate,binary,first]
  change (if ObjectBox.truth v then _ else _) = _
  rw [pos]
  rfl

theorem set_order (s : Bool) (x : String) (rhs : Expr) (h : World) :
    evaluate s (.binary .set (.name x) rhs) h =
      forward (evaluate s rhs h) (store s (lookup h x).isSome x) := by
  rw [evaluate,binary]

theorem property_order (base : lookup h x = some (.object i))
    (right : evaluate s y h = some (.ok v,t)) :
    evaluate s (.binary .set (.property x field) y) h = writeField s i field v t := by
  rw [evaluate,binary,reference,base]
  exact captured right

theorem stops_before_right (left : evaluate s x h = some (.error e,t)) (op : Binary) :
    evaluate s (.binary (.numeric op) x rhs) h = fail t e := by
  rw [evaluate,binary,left]
  rfl

theorem stops_before_conversion (left : evaluate s x h = some (.ok v,t))
    (right : evaluate s y t = some (.error e,u)) (op : Binary) :
    evaluate s (.binary (.numeric op) x y) h = fail u e := by
  rw [evaluate,binary,left]
  dsimp only [forward]
  rw [right]

theorem set_strict_failure (left : lookup h x = none)
    (right : evaluate true y h = some (.ok v,t)) :
    evaluate true (.binary .set (.name x) y) h = fail t .referenceError := by
  rw [set_order,left,right]
  rfl

theorem missing_left (left : lookup h x = none) (op : Binary) :
    evaluate s (.binary (.numeric op) (.name x) rhs) h = fail h .referenceError := by
  rw [evaluate,binary,evaluate,reference,left]
  rfl

theorem arithmetic_operands (ok : evaluate s (.binary (.numeric op) x y) h = some (.ok v,u)) :
    ∃ a t b w, evaluate s x h = some (.ok a,t) ∧ evaluate s y t = some (.ok b,w) ∧
      Calculated op w a b (.ok v,u) := by
  rw [evaluate,binary] at ok
  cases first : evaluate s x h with
  | none => rw [first] at ok; cases ok
  | some p =>
    obtain ⟨c,t⟩ := p
    rw [first] at ok
    cases c with
    | error => cases ok
    | ok a =>
      change forward (evaluate s y t) (fun b w => calculate op w a b) = _ at ok
      cases second : evaluate s y t with
      | none => rw [second] at ok; cases ok
      | some q =>
        obtain ⟨d,w⟩ := q
        rw [second] at ok
        cases d with
        | error => cases ok
        | ok b => exact ⟨a,t,b,w,rfl,second,calculate_iff.mp ok⟩

end JsProof.Test262.BinaryScript
